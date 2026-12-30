module

public import CoulombDynamics.Partition.Law

/-!
# Ordered products of colored perturbations

The scalar coefficients commute. Matrix-valued factors remain in the order
specified by the word. Pairing the product with its adjoint doubles the
number of occurrences but never introduces another random variable.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Matrix Set
open scoped Matrix.Norms.L2Operator Classical BigOperators

variable {I V ι Ω : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype ι] [DecidableEq ι] [Fintype Ω] {b P k slots : ℕ} {ξ T : ℝ}

abbrev Table (V ι : Type*) := Edge V → ℝ → Matrix ι ι ℂ

/-- Bounds needed after passage to the interaction picture. -/
structure Bounded (slots P : ℕ) (ξ T : ℝ) (A : Table V ι) : Prop where
  continuous : ∀ e, ContinuousOn (A e) (Icc 0 T)
  norm : ∀ e, ∀ t ∈ Icc 0 T, ‖A e t‖ ≤ envelope slots ξ e
  size : ∀ e, ∀ t ∈ Icc 0 T, A e t ≠ 0 → e.val.card ≤ P

/-- Generator perturbation for a fixed coloring. -/
def perturb (A : Table V ι) (c : V → ZMod b) (s : ℝ) : Matrix ι ι ℂ :=
  ∑ e, e.centered c • A e s

/-- The matrix coefficient of a word; no commutation of matrices is assumed. -/
def product (A : Table V ι) : {k : ℕ} → (Fin k → ℝ) → (Fin k → Edge V) → Matrix ι ι ℂ
  | 0, _, _ => 1
  | _ + 1, t, e => A (e 0) (t 0) * product A (fun i => t i.succ) (fun i => e i.succ)

omit [Fintype V] [DecidableEq V] in
theorem Bounded.product_norm {A : Table V ι} (h : Bounded slots P ξ T A)
    (t : Fin k → ℝ) (ht : ∀ i, t i ∈ Icc 0 T) (e : Fin k → Edge V) :
    ‖product A t e‖ ≤ ∏ i, envelope slots ξ (e i) := by
  induction k with
  | zero =>
    rw [product, Finset.prod_of_isEmpty]
    exact Frame.unitary_norm_le (one_mem _)
  | succ k ih =>
    rw [product, Fin.prod_univ_succ]
    exact (norm_mul_le ..).trans (mul_le_mul (h.norm _ _ (ht 0))
      (ih _ (fun i => ht i.succ) _) (norm_nonneg _)
      ((norm_nonneg _).trans (h.norm _ _ (ht 0))))

omit [Fintype V] [DecidableEq V] in
theorem Bounded.product_zero {A : Table V ι} (h : Bounded slots P ξ T A)
    (t : Fin k → ℝ) (ht : ∀ i, t i ∈ Icc 0 T) (e : Fin k → Edge V)
    (he : ¬fits P e) : product A t e = 0 := by
  induction k with
  | zero => exact (he (fun i => Fin.elim0 i)).elim
  | succ k ih =>
    rw [product]
    by_cases h0 : A (e 0) (t 0) = 0
    · rw [h0, zero_mul]
    have hn : ¬fits P (fun i : Fin k => e i.succ) := by
      intro hr
      apply he
      intro i
      cases i using Fin.cases with
      | zero => exact h.size _ _ (ht 0) h0
      | succ i => exact hr i
    rw [ih _ (fun i => ht i.succ) _ hn, mul_zero]

omit [DecidableEq V] in
/-- Exact noncommutative word expansion of the perturbation product. -/
theorem ordered_perturb (A : Table V ι) (c : V → ZMod b) (t : Fin k → ℝ) :
    ordered (perturb A c) t = synthesize (product A t) c := by
  induction k with
  | zero => simp [ordered, synthesize, coef, product]
  | succ k ih =>
    rw [ordered, ih, synthesize, synthesize, perturb,
      ← (Fin.consEquiv (fun _ : Fin (k + 1) => Edge V)).sum_comp, Fintype.sum_prod_type]
    simp only [Finset.sum_mul, Finset.mul_sum, Fin.consEquiv_apply, coef, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, product, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (G := ℝ)]

/-- The doubled word for the squared ordered product. -/
def squareProduct (X : (I → Edge V) → Matrix ι ι ℂ) (e : I ⊕ I → Edge V) :=
  X (fun i => e (.inl i)) * (X (fun i => e (.inr i)))ᴴ

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem squareProduct_zero (X : (I → Edge V) → Matrix ι ι ℂ)
    (hX : ∀ e, ¬fits P e → X e = 0) (e : I ⊕ I → Edge V) (he : ¬fits P e) :
    squareProduct X e = 0 := by
  unfold squareProduct
  by_cases hl : fits P (fun i => e (.inl i))
  · have hr : ¬fits P (fun i => e (.inr i)) := by
      intro h
      exact he (Sum.rec hl h)
    rw [hX _ hr, Matrix.conjTranspose_zero, mul_zero]
  · rw [hX _ hl, zero_mul]

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem squareProduct_norm (X : (I → Edge V) → Matrix ι ι ℂ)
    (hX : ∀ e, ‖X e‖ ≤ ∏ i, envelope slots ξ (e i)) (e : I ⊕ I → Edge V) :
    ‖squareProduct X e‖ ≤ ∏ i, envelope slots ξ (e i) := by
  rw [squareProduct, Fintype.prod_sum_type]
  refine (norm_mul_le ..).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_mul (hX _) (hX _) (norm_nonneg _) ((norm_nonneg _).trans (hX _))

omit [DecidableEq V] in
theorem synthesize_square (X : (I → Edge V) → Matrix ι ι ℂ) (c : V → ZMod b) :
    synthesize X c * (synthesize X c)ᴴ = synthesize (squareProduct X) c := by
  unfold synthesize
  rw [← (Equiv.sumArrowEquivProdArrow I I (Edge V)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    coef, Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr, squareProduct]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (G := ℝ)]

/-- Only the `2*k*P`-record law is needed for the remainder. -/
theorem Bounded.second_moment [NeZero b] {A : Table V ι} (h : Bounded slots P ξ T A)
    {C : Ω → V → ZMod b} (hC : LocalLaw C (2 * k * P))
    (t : Fin k → ℝ) (ht : ∀ i, t i ∈ Icc 0 T) {L : ℝ} (hL : 1 ≤ L) :
    ‖mean Ω _ (fun w => ordered (perturb A (C w)) t * (ordered (perturb A (C w)) t)ᴴ)‖ ≤
      mass (Fin k ⊕ Fin k) V slots ξ L b := by
  simp_rw [ordered_perturb, synthesize_square]
  exact hC.norm_expansion (P := P) (by simp [two_mul])
    _ (squareProduct_zero _ (h.product_zero t ht)) hL
    (squareProduct_norm _ (h.product_norm t ht))

end CoulombDynamics.Partition.ColorWord
