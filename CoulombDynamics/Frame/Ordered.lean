module

public import CoulombDynamics.Frame.Dyson

/-!
# Unitary evolution for a continuous skew-adjoint generator

The series of iterated integrals converges on each compact interval. Uniform
summability of the differentiated tail allows us to solve the equation at
every real time, including the endpoints of the simulation interval.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator

open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F U : ℝ → Matrix ι ι ℂ} {T A : ℝ}

theorem dysonTerm_bound_abs (hA : 0 ≤ A) (hB : ∀ t, |t| ≤ T → ‖F t‖ ≤ A)
    (n : ℕ) {t : ℝ} (ht : |t| ≤ T) :
    ‖dysonTerm F n t‖ ≤ (A * |t|)^n / (n.factorial : ℝ) := by
  induction n generalizing t with
  | zero => simpa using unitary_norm_le (one_mem (unitaryGroup ι ℂ))
  | succ n ih =>
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht ⊢
      exact dysonTerm_bound h hA (fun s hs => hB s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans ht)) _
    · rw [abs_of_nonpos h] at ht ⊢
      rw [dysonTerm_succ, intervalIntegral.integral_symm, norm_neg]
      have he := intervalIntegral.integral_comp_neg (a := 0) (b := -t)
        (fun s => F s * dysonTerm F n s)
      rw [neg_neg, neg_zero] at he
      rw [← he]
      apply norm_integral_majorant (neg_nonneg.mpr h) n
      intro s hs
      have hh : |-s| ≤ T := by rw [abs_neg, abs_of_nonneg hs.1]; exact hs.2.trans ht
      have hi := ih hh
      rw [abs_neg, abs_of_nonneg hs.1] at hi
      exact (norm_mul_le _ _).trans (mul_le_mul (hB _ hh) hi (norm_nonneg _) hA)

theorem continuous_bound (hF : Continuous F) (T : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ t, |t| ≤ T → ‖F t‖ ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hF.continuousOn
  exact ⟨max 0 A, le_max_left _ _, fun t ht =>
    (hA t (abs_le.mp ht)).trans (le_max_right _ _)⟩

theorem dyson_summable (hF : Continuous F) (t : ℝ) :
    Summable (fun k => dysonTerm F k t) := by
  obtain ⟨A, ha, hb⟩ := continuous_bound hF |t|
  exact Summable.of_norm_bounded (Real.summable_pow_div_factorial (A * |t|))
    (fun k => dysonTerm_bound_abs ha hb k le_rfl)

/-- Ordered exponential, with the most recent factor on the left. -/
def ordered (F : ℝ → Matrix ι ι ℂ) (t : ℝ) :=
  1 + ∑' n, dysonTerm F (n + 1) t

@[simp] theorem ordered_zero (F : ℝ → Matrix ι ι ℂ) : ordered F 0 = 1 := by
  simp [ordered]

theorem ordered_eq_tsum (hF : Continuous F) (t : ℝ) :
    ordered F t = ∑' n, dysonTerm F n t := by
  rw [(dyson_summable hF t).tsum_eq_zero_add]
  rfl

theorem ordered_deriv (hF : Continuous F) (t : ℝ) :
    HasDerivAt (ordered F) (F t * ordered F t) t := by
  let R := |t| + 1
  have hr : 0 < R := by unfold R; positivity
  have ht : |t| < R := by unfold R; linarith
  obtain ⟨A, ha, hb⟩ := continuous_bound hF R
  have he : HasDerivAt (fun s => ∑' n, dysonTerm F (n + 1) s)
      (∑' n, F t * dysonTerm F n t) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n s => dysonTerm F (n + 1) s)
      (g' := fun n s => F s * dysonTerm F n s)
      ((Real.summable_pow_div_factorial (A * R)).mul_left A)
      (isOpen_Ioo (a := -R) (b := R)) isPreconnected_Ioo
      (fun n s _ => dysonTerm_deriv hF n s) ?_ (y₀ := 0) ⟨neg_lt_zero.mpr hr, hr⟩ ?_ (abs_lt.mp ht)
    · intro n s hs
      have hs' : |s| ≤ R := (abs_lt.mpr hs).le
      have hns := dysonTerm_bound_abs ha hb n hs'
      have hlt := pow_le_pow_left₀ (mul_nonneg ha (abs_nonneg s)) (mul_le_mul_of_nonneg_left hs' ha) n
      exact (norm_mul_le _ _).trans (mul_le_mul (hb s hs')
        (hns.trans (div_le_div_of_nonneg_right hlt (by positivity))) (norm_nonneg _) ha)
    · simp
  rw [(dyson_summable hF t).tsum_mul_left, ← ordered_eq_tsum hF] at he
  exact he.const_add 1

theorem ordered_continuous (hF : Continuous F) : Continuous (ordered F) :=
  continuous_iff_continuousAt.mpr fun t => (ordered_deriv hF t).continuousAt

theorem adjoint_deriv {U : ℝ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {t : ℝ}
    (h : HasDerivAt U X t) : HasDerivAt (fun x => (U x)ᴴ) Xᴴ t :=
  h.star

theorem adjoint_ordered_deriv (hF : Continuous F) (hsk : ∀ t, (F t)ᴴ = -F t) (t : ℝ) :
    HasDerivAt (fun s => (ordered F s)ᴴ) (-((ordered F t)ᴴ * F t)) t := by
  have hh := adjoint_deriv (ordered_deriv hF t)
  rw [conjTranspose_mul, hsk, mul_neg] at hh
  exact hh

theorem ordered_unitary (hF : Continuous F) (hsk : ∀ t, (F t)ᴴ = -F t) (t : ℝ) :
    ordered F t ∈ unitaryGroup ι ℂ := by
  let f := fun s => (ordered F s)ᴴ * ordered F s
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    apply ((adjoint_ordered_deriv hF hsk s).mul (ordered_deriv hF s)).congr_deriv
    simp only [neg_mul, mul_assoc, neg_add_cancel]
  have he := is_const_of_deriv_eq_zero (f := f)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [mem_unitaryGroup_iff, mul_eq_one_comm]
  change f t = 1
  simp [he, show f 0 = 1 by simp [f]]

end CoulombDynamics.Frame
