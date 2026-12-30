module

public import CoulombDynamics.Frame.Dyson

/-!
# Ordered integration with a linear observation

The linear observation may average a family of evolutions, or combine
different palettes with signed coefficients. At each integral we compose it
with left multiplication. Thus a uniform bound on observed products gives
the simplex factorial without first taking norms of the random factors.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Set MeasureTheory
open scoped Nat Matrix.Norms.L2Operator

section Ring

variable {E H : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {F : ℝ → E} {T C : ℝ}

/-- A time-ordered product, with the first coordinate acting last. -/
def ordered (F : ℝ → E) : {k : ℕ} → (Fin k → ℝ) → E
  | 0, _ => 1
  | _ + 1, t => F (t 0) * ordered F (fun i => t i.succ)

omit [NormedAlgebra ℝ E] [CompleteSpace E] in
@[simp] theorem ordered_cons (F : ℝ → E) {k : ℕ} (s : ℝ) (t : Fin k → ℝ) :
    ordered F (Fin.cons s t) = F s * ordered F t := by
  simp [ordered]

omit [CompleteSpace H] in
theorem norm_simplex (f : ℝ → H) (hT : 0 ≤ T) (k : ℕ)
    (h : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ C * (t ^ k / k !)) :
    ‖∫ t in (0 : ℝ)..T, f t‖ ≤ C * (T ^ (k + 1) / (k + 1) !) := by
  have hi : (∫ t in (0 : ℝ)..T, C * (t ^ k / k !)) =
      C * (T ^ (k + 1) / (k + 1) !) := by
    rw [intervalIntegral.integral_const_mul]
    simpa using congrArg (C * ·) (Frame.integral_majorant 1 T k)
  rw [← hi]
  exact intervalIntegral.norm_integral_le_of_norm_le hT
    (Filter.Eventually.of_forall fun t ht => h t (Ioc_subset_Icc_self ht))
    ((by fun_prop : Continuous (fun t : ℝ => C * (t ^ k / k !))).intervalIntegrable _ _)

/-- One induction handles the complete terms and the unexpanded remainder. -/
theorem observed_bound (R : ℕ → ℝ → E) (D : E →L[ℝ] H)
    (hT : 0 ≤ T) (hF : ContinuousOn F (Icc 0 T))
    (hR : ∀ i, ContinuousOn (R i) (Icc 0 T))
    (step : ∀ i, ∀ t ∈ Icc 0 T, R (i + 1) t = ∫ s in (0 : ℝ)..t, F s * R i s)
    (k : ℕ) (h : ∀ t : Fin k → ℝ, (∀ i, t i ∈ Icc 0 T) →
      ∀ s ∈ Icc 0 T, ‖D (ordered F t * R 0 s)‖ ≤ C) :
    ‖D (R k T)‖ ≤ C * (T ^ k / k !) := by
  induction k generalizing T D with
  | zero =>
    simpa [ordered] using h (fun _ => 0) (fun i => Fin.elim0 i) T (right_mem_Icc.mpr hT)
  | succ k ih =>
    rw [step k T (right_mem_Icc.mpr hT),
      ← D.intervalIntegral_comp_comm (f := fun s => F s * R k s)
        ((hF.mul (hR k)).intervalIntegrable_of_Icc hT)]
    refine norm_simplex _ hT k fun s hs => ?_
    have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    let D' := D.comp (ContinuousLinearMap.mul ℝ E (F s))
    refine ih D' hs.1 (hF.mono hsub) (fun i => (hR i).mono hsub)
      (fun i t ht => step i t (hsub ht)) ?_
    intro t ht u hu
    have hcons : ∀ i, (Fin.cons s t : Fin (k + 1) → ℝ) i ∈ Icc 0 T := by
      intro i
      cases i using Fin.cases with
      | zero => simpa using hs
      | succ i => simpa using hsub (ht i)
    simpa [D', mul_assoc] using h (Fin.cons s t) hcons u (hsub hu)

end Ring

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {F U : ℝ → Ω → Matrix ι ι ℂ} {T : ℝ}

/-- A finite family of exact time evolutions. -/
structure Evolution (T : ℝ) (F U : ℝ → Ω → Matrix ι ι ℂ) : Prop where
  continuous : ContinuousOn F (Icc 0 T)
  initial : U 0 = 1
  derivative : ∀ t ∈ Icc 0 T, ∀ w, HasDerivAt (fun s => U s w) (F t w * U t w) t
  unitary : ∀ t ∈ Icc 0 T, ∀ w, U t w ∈ Matrix.unitaryGroup ι ℂ

def term (F : ℝ → Ω → Matrix ι ι ℂ) (k : ℕ) (t : ℝ) (w : Ω) :=
  Frame.dysonTerm (fun s => F s w) k t

def remainder (F U : ℝ → Ω → Matrix ι ι ℂ) (k : ℕ) (t : ℝ) :=
  U t - ∑ i ∈ range k, term F i t

omit [Fintype Ω] in
@[simp] theorem term_zero (F : ℝ → Ω → Matrix ι ι ℂ) (t : ℝ) : term F 0 t = 1 := rfl

omit [Fintype Ω] in
@[simp] theorem remainder_zero (F U : ℝ → Ω → Matrix ι ι ℂ) (t : ℝ) :
    remainder F U 0 t = U t := by simp [remainder]

omit [Fintype Ω] in
theorem Evolution.paths (h : Evolution T F U) : ContinuousOn U (Icc 0 T) :=
  continuousOn_pi.mpr fun w => HasDerivAt.continuousOn (fun t ht => h.derivative t ht w)

omit [Fintype Ω] in
theorem term_continuous (hT : 0 ≤ T) (hF : ContinuousOn F (Icc 0 T)) (k : ℕ) :
    ContinuousOn (term F k) (Icc 0 T) :=
  continuousOn_pi.mpr fun w => Frame.dysonTerm_continuousOn hT (continuousOn_pi.mp hF w) k

omit [Fintype Ω] in
theorem Evolution.remainder_continuous (h : Evolution T F U) (hT : 0 ≤ T) (k : ℕ) :
    ContinuousOn (remainder F U k) (Icc 0 T) :=
  h.paths.sub (continuousOn_finsetSum _ (fun i _ => term_continuous hT h.continuous i))

theorem term_step (hT : 0 ≤ T) (hF : ContinuousOn F (Icc 0 T)) (k : ℕ) :
    term F (k + 1) T = ∫ s in (0 : ℝ)..T, F s * term F k s := by
  funext w
  let D : (Ω → Matrix ι ι ℂ) →L[ℝ] Matrix ι ι ℂ := ContinuousLinearMap.proj w
  exact D.intervalIntegral_comp_comm ((hF.mul (term_continuous hT hF k)).intervalIntegrable_of_Icc hT)

theorem Evolution.remainder_step (h : Evolution T F U) (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    remainder F U (k + 1) t = ∫ s in (0 : ℝ)..t, F s * remainder F U k s := by
  funext w
  have hT := ht.1.trans ht.2
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let D : (Ω → Matrix ι ι ℂ) →L[ℝ] Matrix ι ι ℂ := ContinuousLinearMap.proj w
  have hc := (h.continuous.mul (h.remainder_continuous hT k)).mono hsub
  refine Eq.trans ?_ (D.intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc ht.1))
  have he := Frame.dyson_residual ht.1 ((continuousOn_pi.mp h.continuous w).mono hsub)
    (U := fun t => U t w) (congrFun h.initial w) (fun s hs => h.derivative s (hsub hs) w) k
  simpa only [remainder, Pi.sub_apply, Finset.sum_apply, term, D, ContinuousLinearMap.proj_apply,
    Pi.mul_apply] using he

end CoulombDynamics.Partition.ColorWord
