module

public import CoulombDynamics.Partition.LowOrders

/-!
# Mean propagator estimate in the interaction picture

We average the exact remainder first. In the last integral the unitary
can then be eliminated by operator Cauchy--Schwarz. Each random product
that is expanded has at most twice the truncation degree.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Matrix Set
open scoped Matrix.Norms.L2Operator Classical BigOperators Nat

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {B A K slots q r P : ℕ} {ξ β L T : ℝ} [NeZero B] [NeZero A]
  {Y : ℕ → Type*} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)]
  {C : ∀ j, Y j → V → ZMod (colorNode B A j)}
  {G : Table V ι} {U : ℝ → Samples K Y → Matrix ι ι ℂ}

/-- Cauchy--Schwarz estimate before the simplex integration. -/
theorem Bounded.observed_unitary (hG : Bounded slots P ξ T G)
    (hC : ∀ j : Fin K, LocalLaw (C j.val) (2 * q * P)) (hL : 1 ≤ L)
    (t : Fin q → ℝ) (ht : ∀ i, t i ∈ Icc 0 T)
    (W : Samples K Y → Matrix ι ι ℂ) (hW : ∀ w, W w ∈ Matrix.unitaryGroup ι ℂ) :
    ‖extrapolate B A K Y _ (ordered (joint K C G) t * W)‖ ≤
      ∑ j : Fin K, |weight B A K j.val| *
        Real.sqrt (mass (Fin q ⊕ Fin q) V slots ξ L (colorNode B A j.val)) := by
  rw [extrapolate_apply]
  refine (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [Pi.mul_apply, ordered_apply]
  refine (mean_mul_unitary (fun w => ordered (perturb G (C j.val w)) t)
    (fun w => W ⟨j, w⟩) (fun w => hW ⟨j, w⟩)).trans ?_
  exact Real.sqrt_le_sqrt (hG.second_moment (hC j) t ht hL)

/-- The first omitted term includes the exact, unexpanded propagator. -/
theorem Regime.remainder_bound (h : Regime slots q r ξ β L T) (p : Palette B A K q r β)
    (hs : Fintype.card V ≤ slots) (hG : Bounded slots P ξ T G)
    (hC : ∀ j : Fin K, LocalLaw (C j.val) (2 * q * P))
    (hU : Evolution T (joint K C G) U) :
    ‖extrapolate B A K Y _ (ColorWord.remainder (joint K C G) U q T)‖ ≤ 2 * (1 / 16) ^ q := by
  have ho (t : Fin q → ℝ) (ht : ∀ i, t i ∈ Icc 0 T) (s : ℝ) (hs' : s ∈ Icc 0 T) :=
    hG.observed_unitary hC h.penalty t ht (U s) (hU.unitary s hs')
  simp_rw [← remainder_zero (joint K C G) U] at ho
  refine (observed_bound (ColorWord.remainder (joint K C G) U) _ h.time hU.continuous
    (hU.remainder_continuous h.time) hU.remainder_step q ho).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (g := fun j : Fin K => |weight B A K j.val| * (1 / 16) ^ q) ?_).trans ?_
  · intro j _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (h.remainder hs (p.high j) (by simp [two_mul])) (abs_nonneg _)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right p.variation (by positivity)

/-- Only the empty word is retained in the low-order interpolation. -/
theorem Regime.partial_bound (h : Regime slots q r ξ β L T) (p : Palette B A K q r β)
    (hs : Fintype.card V ≤ slots) (hG : Bounded slots P ξ T G)
    (hC : ∀ j : Fin K, LocalLaw (C j.val) (2 * q * P)) :
    ‖extrapolate B A K Y _ (∑ i ∈ range q, term (joint K C G) i T) - 1‖ ≤
      2 * (1 / 16) ^ q := by
  let D := extrapolate B A K Y (Matrix ι ι ℂ)
  let R := fun k => D (term (joint K C G) k T)
  have he : (D (∑ i ∈ range q, term (joint K C G) i T) - 1) =
      ∑ i ∈ range q, (R i - if i = 0 then 1 else 0) := by
    rw [map_sum, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr h.positive)]
  rw [he]
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun i => 2 * allowance q i) ?_).trans ?_)
  · intro i hi
    by_cases h0 : i = 0
    · subst i
      have h1 : R 0 = 1 := extrapolate_const p.base p.spacing p.count Y (1 : Matrix ι ι ℂ)
      simp only [h1, ite_true, sub_self, norm_zero]
      unfold allowance
      positivity
    · rw [ite_eq_right h0, sub_zero]
      exact h.term_bound p hs hG hC (Nat.pos_of_ne_zero h0) (mem_range.mp hi)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (allowance_sum h.positive) (by norm_num)

/-- Signed extrapolation for the full interaction-picture evolution. -/
theorem Regime.perturbation (h : Regime slots q r ξ β L T) (p : Palette B A K q r β)
    (hs : Fintype.card V ≤ slots) (hG : Bounded slots P ξ T G)
    (hC : ∀ j : Fin K, LocalLaw (C j.val) (2 * q * P))
    (hU : Evolution T (joint K C G) U) :
    ‖extrapolate B A K Y _ (U T) - 1‖ ≤ 4 * (1 / 16) ^ q := by
  have hr := h.remainder_bound p hs hG hC hU
  rw [ColorWord.remainder, map_sub] at hr
  have ha := (norm_add_le _ _).trans (add_le_add hr (h.partial_bound p hs hG hC))
  rw [sub_add_sub_cancel] at ha
  exact ha.trans_eq (by ring)

end CoulombDynamics.Partition.ColorWord
