module

public import Mathlib

/-!
# Ordered integrals for time-dependent matrix evolution

The zeroth term is the identity. The latest time multiplies on the left.
The remainder estimate takes the exact unitary as its initial bound, which
avoids introducing an exponential prefactor depending on the time interval.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator

open Set MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F U : ℝ → Matrix ι ι ℂ} {T A : ℝ}

/-- Ordered Dyson coefficients. -/
def dysonTerm (F : ℝ → Matrix ι ι ℂ) : ℕ → ℝ → Matrix ι ι ℂ
  | 0, _ => 1
  | n + 1, t => ∫ s in (0 : ℝ)..t, F s * dysonTerm F n s

@[simp] theorem dysonTerm_zero (F : ℝ → Matrix ι ι ℂ) (t : ℝ) :
    dysonTerm F 0 t = 1 := rfl

theorem dysonTerm_succ (F : ℝ → Matrix ι ι ℂ) (n : ℕ) (t : ℝ) :
    dysonTerm F (n + 1) t = ∫ s in (0 : ℝ)..t, F s * dysonTerm F n s := rfl

@[simp] theorem dysonTerm_succ_zero (F : ℝ → Matrix ι ι ℂ) (n : ℕ) :
    dysonTerm F (n + 1) 0 = 0 := by simp [dysonTerm_succ]

theorem dysonTerm_continuousOn (hT : 0 ≤ T) (hF : ContinuousOn F (Icc 0 T)) (n : ℕ) :
    ContinuousOn (dysonTerm F n) (Icc 0 T) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    have hc : IntegrableOn (fun s => F s * dysonTerm F n s) (Icc 0 T) volume :=
      (hF.mul ih).integrableOn_Icc
    rw [← uIcc_of_le hT] at hc ⊢
    exact intervalIntegral.continuousOn_primitive_interval hc

theorem dysonTerm_continuous (hF : Continuous F) (n : ℕ) : Continuous (dysonTerm F n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_iff_continuousAt.mpr fun t =>
      (intervalIntegral.integral_hasDerivAt_right ((hF.mul ih).intervalIntegrable 0 t)
        (hF.mul ih).stronglyMeasurable.stronglyMeasurableAtFilter
        (hF.mul ih).continuousAt).continuousAt

theorem dysonTerm_deriv (hF : Continuous F) (n : ℕ) (t : ℝ) :
    HasDerivAt (dysonTerm F (n + 1)) (F t * dysonTerm F n t) t := by
  have hc := hF.mul (dysonTerm_continuous hF n)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Antiderivative of the scalar majorant. -/
theorem integral_majorant (A t : ℝ) (n : ℕ) :
    (∫ s in (0 : ℝ)..t, A * ((A * s) ^ n / (n.factorial : ℝ))) =
    (A * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
  push_cast
  rw [zero_pow (Nat.succ_ne_zero n)]
  field_simp
  ring

theorem norm_integral_majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hT : 0 ≤ T) (n : ℕ)
    (hf : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ A * ((A * s) ^ n / (n.factorial : ℝ))) :
    ‖∫ s in (0 : ℝ)..T, f s‖ ≤ (A * T) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [← integral_majorant]
  exact intervalIntegral.norm_integral_le_of_norm_le hT
    (Filter.Eventually.of_forall fun s hs => hf s (Ioc_subset_Icc_self hs))
    ((by fun_prop : Continuous (fun s : ℝ => A * ((A * s) ^ n / (n.factorial : ℝ)))).intervalIntegrable _ _)

theorem unitary_norm_le {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) :
    ‖W‖ ≤ 1 :=
  CStarRing.norm_le_one_of_mem_unitary hW

theorem dysonTerm_bound (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ A)
    (n : ℕ) : ‖dysonTerm F n T‖ ≤ (A * T) ^ n / (n.factorial : ℝ) := by
  induction n generalizing T with
  | zero => simpa using unitary_norm_le (one_mem (unitaryGroup ι ℂ))
  | succ n ih =>
    rw [dysonTerm_succ]
    apply norm_integral_majorant hT n
    intro t ht
    exact (norm_mul_le _ _).trans (mul_le_mul (hB _ ht)
      (ih ht.1 (fun s hs => hB s ⟨hs.1, hs.2.trans ht.2⟩)) (norm_nonneg _) hA)

theorem dyson_residual (hT : 0 ≤ T) (hF : ContinuousOn F (Icc 0 T))
    (hU0 : U 0 = 1) (hU : ∀ t ∈ Icc 0 T, HasDerivAt U (F t * U t) t)
    (p : ℕ) :
    U T - ∑ k ∈ Finset.range (p + 1), dysonTerm F k T =
      ∫ s in (0 : ℝ)..T, F s * (U s - ∑ k ∈ Finset.range p, dysonTerm F k s) := by
  have hc : ContinuousOn U (Icc 0 T) := HasDerivAt.continuousOn hU
  have h₁ : IntervalIntegrable (fun s => F s * U s) volume 0 T :=
    (hF.mul hc).intervalIntegrable_of_Icc hT
  have h₂ (k : ℕ) : IntervalIntegrable (fun s => F s * dysonTerm F k s) volume 0 T :=
    (hF.mul (dysonTerm_continuousOn hT hF k)).intervalIntegrable_of_Icc hT
  have h₃ : (∫ s in (0 : ℝ)..T, F s * U s) = U T - U 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hT]) h₁
  have h₄ : IntervalIntegrable (fun s => ∑ k ∈ Finset.range p, F s * dysonTerm F k s) volume 0 T := by
    rw [show (fun s => ∑ k ∈ Finset.range p, F s * dysonTerm F k s) =
        (∑ k ∈ Finset.range p, fun s => F s * dysonTerm F k s) by
      funext s
      rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum (Finset.range p)
      (f := fun k s => F s * dysonTerm F k s) (fun k _ => h₂ k)
  simp_rw [mul_sub, Finset.mul_sum]
  rw [intervalIntegral.integral_sub h₁ h₄,
    intervalIntegral.integral_finsetSum (f := fun k s => F s * dysonTerm F k s) (fun k _ => h₂ k), h₃, hU0, Finset.sum_range_succ']
  simp_rw [dysonTerm_succ, dysonTerm_zero]
  abel

/-- Truncation after orders zero through p−1 with exact evolution in the
first omitted term. The proof requires no analytic continuation in time. -/
theorem dyson_error (hT : 0 ≤ T) (hF : ContinuousOn F (Icc 0 T))
    (hA : 0 ≤ A) (hB : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ A) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U (F t * U t) t)
    (hUni : ∀ t ∈ Icc 0 T, U t ∈ unitaryGroup ι ℂ) (p : ℕ) :
    ‖U T - ∑ k ∈ Finset.range p, dysonTerm F k T‖ ≤ (A * T)^p / (p.factorial : ℝ) := by
  induction p generalizing T with
  | zero => simpa using unitary_norm_le (hUni T (right_mem_Icc.mpr hT))
  | succ p ih =>
    rw [dyson_residual hT hF hU0 hU]
    apply norm_integral_majorant hT p
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    exact (norm_mul_le _ _).trans (mul_le_mul (hB t ht)
      (ih ht.1 (hF.mono hsub) (fun s hs => hB s (hsub hs)) (fun s hs => hU s (hsub hs))
        (fun s hs => hUni s (hsub hs))) (norm_nonneg _) hA)

end CoulombDynamics.Frame
