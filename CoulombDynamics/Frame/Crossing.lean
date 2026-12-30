module

public import CoulombDynamics.Frame.Expansion

/-!
# The first excluded degree

A conjugation with q degrees left is expanded at every index j < q and
left intact at every index j ≥ q. This is a split by degree, not by the
number of commutators. In particular the unfiltered terminal chain in the
derivative of the rotated Hamiltonian is estimated separately.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem bracket_sum_left {α : Type*} (S : Finset α) (X : α → Matrix ι ι ℂ) (Y : Matrix ι ι ℂ) :
    bracket (∑ a ∈ S, X a) Y = ∑ a ∈ S, bracket (X a) Y := by
  simp only [bracket, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
theorem bracket_sum_right {α : Type*} (S : Finset α) (X : α → Matrix ι ι ℂ) (Y : Matrix ι ι ℂ) :
    bracket Y (∑ a ∈ S, X a) = ∑ a ∈ S, bracket Y (X a) := by
  simp only [bracket, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

theorem pad_sum {M : Type*} [AddCommMonoid M] {q p : ℕ} (h : q ≤ p) (f : ℕ → M) :
    ∑ j ∈ Finset.range q, f j = ∑ j ∈ Finset.range p, if j < q then f j else 0 := by
  rw [← Finset.sum_filter, show (Finset.range p).filter (fun j => j < q) = Finset.range q by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega]

/-- Bounds do not require continuity of the matrix function on crossing branches. -/
theorem norm_weighted_integral {a t : ℝ} {F : ℝ → Matrix ι ι ℂ} (ht : t ∈ Icc 0 1)
    (j : ℕ) (hf : ∀ s ∈ Icc 0 t, ‖F s‖ ≤ a) :
    ‖∫ s in (0 : ℝ)..t, s^j • F s‖ ≤ a := by
  have ha := (norm_nonneg _).trans (hf t ⟨ht.1, le_rfl⟩)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := a) ?_).trans
  · rw [sub_zero, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right ha ht.2
  intro s hs
  rw [uIoc_of_le ht.1] at hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le j)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.1.le (hs.2.trans ht.2))).trans
    (hf s ⟨hs.1.le, hs.2⟩)

variable (E : ι → ℝ) (D : ℝ) (V : Matrix ι ι ℂ) (p : ℕ)

/-- Conjugate a fixed observable by the exact coupling rotation. -/
def orbit (X : Matrix ι ι ℂ) (t : ℝ) := transport (rotation E D V p t) X

theorem orbit_continuous (X : Matrix ι ι ℂ) : Continuous (orbit E D V p X) := by
  have h := rotation_continuous E D V p
  unfold orbit transport
  fun_prop

theorem orbit_integral (hV : Vᴴ = V) (X : Matrix ι ι ℂ) (t : ℝ) :
    orbit E D V p X t = X + ∑ j ∈ Finset.range p,
      ∫ s in (0 : ℝ)..t, s^j • orbit E D V p (bracket (inverseCoeff E D V j) X) s := by
  let G := fun s => transport (rotation E D V p s) (bracket (generator E D V p s) X)
  have hc : Continuous G := by
    have h := rotation_continuous E D V p
    have hk := generator_continuous E D V p
    unfold G transport bracket
    fun_prop
  have he : (∫ s in (0 : ℝ)..t, G s) = orbit E D V p X t - X := by
    have hd s : HasDerivAt (orbit E D V p X) (G s) s :=
      transport_const_deriv (rotation_deriv E D V p s) (generator_adjoint E D V hV p s) X
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
    simp [orbit]
  rw [add_comm, ← sub_eq_iff_eq_add, ← he]
  let f := fun (j : ℕ) (s : ℝ) => s^j • orbit E D V p (bracket (inverseCoeff E D V j) X) s
  have hf (j : ℕ) : Continuous (f j) :=
    (continuous_id.pow j).smul (orbit_continuous E D V p _)
  rw [← intervalIntegral.integral_finsetSum (f := f) (fun j _ => (hf j).intervalIntegrable _ _)]
  congr 1
  funext s
  simp only [G, generator, bracket_sum_left, bracket_smul_left, transport_sum, transport_smul]
  simp only [complex_power_smul, f, orbit, inverseCoeff]

/-- Exact residual after spending q degrees on the conjugation of X. -/
def discrepancy (q : ℕ) (X : Matrix ι ι ℂ) (t : ℝ) :=
  orbit E D V p X t - conjugatePoly (inverseCoeff E D V) q X t

theorem discrepancy_step (hV : Vᴴ = V) {q : ℕ} (hq : q ≤ p)
    (X : Matrix ι ι ℂ) (t : ℝ) :
    discrepancy E D V p q X t =
      ∑ j ∈ Finset.range p, ∫ s in (0 : ℝ)..t, s^j •
        (if j < q then discrepancy E D V p (q - (j + 1)) (bracket (inverseCoeff E D V j) X) s
         else orbit E D V p (bracket (inverseCoeff E D V j) X) s) := by
  rw [discrepancy, orbit_integral E D V p hV, conjugatePoly_step, add_sub_add_left_eq_sub,
    pad_sum hq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j < q
  · simp only [ite_eq_left hj, discrepancy, smul_sub]
    symm
    apply intervalIntegral.integral_sub
    · exact ((continuous_id.pow j).smul (orbit_continuous E D V p _)).intervalIntegrable _ _
    · exact ((continuous_id.pow j).smul (conjugatePoly_continuous _ _ _)).intervalIntegrable _ _
  · simp only [ite_eq_right hj, sub_zero]

/-- A single ordered expression with one terminal low-pass chain. Indices
j are zero-based, while the constructor records the true total degree. -/
inductive Nested : ℕ → Matrix ι ι ℂ → Prop
  | start (j : ℕ) : Nested (j + 1) (lowCoeff E D V j)
  | step {n : ℕ} {X : Matrix ι ι ℂ} (h : Nested n X) (j : ℕ) :
      Nested (n + j + 1) (bracket (inverseCoeff E D V j) X)

/-- A uniform estimate for the first omitted expressions suffices. Branches
that cross the threshold terminate under the exact unitary rotation. -/
theorem discrepancy_bound (hV : Vᴴ = V) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, p < n → n ≤ 2 * p → ∀ X, Nested E D V n X → ‖X‖ ≤ B)
    {n q : ℕ} (hq : n + q = p) {X : Matrix ι ι ℂ} (hX : Nested E D V n X)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖discrepancy E D V p q X t‖ ≤ ((p : ℝ) + 1)^(q + 1) * B := by
  induction q using Nat.strong_induction_on generalizing n X t with
  | ind q ih =>
    rw [discrepancy_step E D V p hV (show q ≤ p by omega)]
    have hp : 1 ≤ (p : ℝ) + 1 := by simp
    apply (norm_sum_le _ _).trans
    trans ∑ _ ∈ Finset.range p, ((p : ℝ) + 1)^q * B
    · apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      apply norm_weighted_integral ht j
      intro s hs
      have hnest := hX.step j
      split
      next hjq =>
        apply (ih (q - (j + 1)) (by omega) (by omega : n + j + 1 + (q - (j + 1)) = p)
          hnest ⟨hs.1, hs.2.trans ht.2⟩).trans
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by omega)) hB
      next hjq =>
        rw [orbit, transport_norm (rotation_unitary E D V p hV s)]
        exact (hb _ (by omega : p < n + j + 1) (by omega) _ hnest).trans
          (le_mul_of_one_le_left hB (one_le_pow₀ hp))
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end CoulombDynamics.Frame
