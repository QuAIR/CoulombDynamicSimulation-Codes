module

public import CoulombDynamics.Leaf.Sampling

/-!
# A dyadic linear combination of ordered products

This construction accepts a ticket exactly when its integer value is
below the rounded threshold. The rejected order and all unused times are
included in the average. The resulting block is at scale two.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace

namespace Grid

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N p r : ℕ} {A h T : ℝ}
  (B : ℕ → Matrix ι ι ℂ)

abbrev Coins (p N r : ℕ) := Word (p+1) × (Fin (p+1) → Fin N) × Fin r

def tilt (A T : ℝ) (k : ℕ) := coefficient k (2*A*T)

theorem tilt_nonneg (ha : 0 ≤ A) (ht : 0 ≤ T) (k : ℕ) : 0 ≤ tilt A T k :=
  coefficient_nonnegative _ (by positivity)

theorem tilt_le (ha : 0 ≤ A) (ht : 0 ≤ T) (hat : A*T ≤ 1/2) (k : ℕ) : tilt A T k ≤ 1 :=
  (coefficient_le _ (by positivity : 0 ≤ 2*A*T)).trans
    (pow_le_one₀ (by positivity) (by linarith))

def meanWord (N k : ℕ) :=
  average fun u : Fin k → Fin N => word B (sample u)

theorem meanWord_eq (N k : ℕ) :
    meanWord B N k = ((N : ℝ)^k)⁻¹ • wordSum B N k := by
  rw [meanWord, average, wordSum_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow]

theorem meanWord_bound (hN : 0 < N) (hb : ∀ i < N, ‖B i‖ ≤ 1) (k : ℕ) :
    ‖meanWord B N k‖ ≤ 1 := by
  rw [meanWord, average, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply le_trans (b := (Fintype.card (Fin k → Fin N) : ℝ)⁻¹ * ∑ _ : Fin k → Fin N, (1:ℝ)^k)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => sample_bound zero_le_one hb u)
  · simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_fun, Fintype.card_fin]
    exact (inv_mul_cancel₀ (by positivity)).le

theorem list_scale (A : ℝ) (xs : List ℕ) :
    (xs.map (fun i => A • B i)).prod = (A^xs.length) • (xs.map B).prod := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ',
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (A ^ xs.length) A]

theorem wordSum_scale (A : ℝ) (N k : ℕ) :
    wordSum (fun i => A • B i) N k = A^k • wordSum B N k := by
  rw [wordSum_eq, wordSum_eq, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [word, word, list_scale]
  simp [sortTimes, sample]

theorem term_scale (hN : 0 < N) (A h : ℝ) (k : ℕ) :
    term (fun i => A • B i) h N k =
      ((1/2:ℝ)^k * tilt A (N*h) k) • meanWord B N k := by
  rw [term, meanWord_eq, wordSum_scale, smul_smul, smul_smul]
  congr 1
  unfold tilt coefficient
  simp only [mul_pow, div_pow, one_pow]
  field_simp

/-- The action obtained for one fixed binary branch, projected on success. -/
def outcome (A T : ℝ) (u : Coins p N r) : Matrix ι ι ℂ :=
  selected (p+1) (fun k => ticket r (cut r (tilt A T k))
    (word B ((sample u.2.1).take k)) u.2.2) u.1

/-- The matrix represented after removing the scale two. -/
def approximation (A T : ℝ) (N r p : ℕ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range (p+1),
    ((1/2:ℝ)^k * ((cut r (tilt A T k) : ℝ)/r)) • meanWord B N k

theorem outcome_mean (ha : 0 ≤ A) (ht : 0 ≤ T) (hat : A*T ≤ 1/2)
    (hN : 0 < N) (p r : ℕ) :
    average (outcome B A T : Coins p N r → _) = (2:ℂ)⁻¹ • approximation B A T N r p := by
  let f (k : ℕ) := ((cut r (tilt A T k) : ℝ)/r) • meanWord B N k
  have he : average (outcome B A T : Coins p N r → _) = average (selected (p+1) f) := by
    rw [average_prod]
    apply average_congr
    intro x
    by_cases ho : order (p+1) x < p+1
    · simp only [outcome, selected, ho, ite_true]
      rw [average_prod]
      simp_rw [ticket_sum (cut_le r (tilt_le ha ht hat _))]
      rw [average_smul]
      unfold f
      rw [meanWord_eq]
      exact congrArg (fun m => ((cut r (tilt A T (order (p+1) x)) : ℝ)/r) • m)
        (average_take hN ho.le (word B))
    · simp [outcome, selected, ho]
  rw [he, selected_sum, approximation, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold f
  have hs (c : ℝ) (X : Matrix ι ι ℂ) : (c:ℂ) • X = c • X := by ext; simp [Complex.real_smul]
  rw [smul_smul, show (2:ℂ)⁻¹ = (↑((1:ℝ)/2) : ℂ) by norm_num, hs,
    smul_smul, pow_succ', mul_assoc]

theorem approximation_error (hN : 0 < N) (hr : 0 < r) (ha : 0 ≤ A) (hh : 0 ≤ h)
    (hb : ∀ i < N, ‖B i‖ ≤ 1) (p : ℕ) :
    ‖approximation B A (N*h) N r p - series (fun i => A • B i) h N p‖ ≤ 2/r := by
  rw [approximation, series, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ k ∈ Finset.range (p+1), ((1:ℝ)/2)^k * (1/r))
  · apply Finset.sum_le_sum
    intro k _
    rw [term_scale _ hN, ← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((1:ℝ)/2)^k)]
    apply (mul_le_of_le_one_right (by positivity) (meanWord_bound B hN hb _)).trans
    exact mul_le_mul_of_nonneg_left
      (cut_error hr (tilt_nonneg ha (by positivity) _)) (by positivity)
  · rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (geometric_bound _) (by positivity : (0:ℝ) ≤ 1/r)).trans_eq
      (by ring)

end Grid
end CoulombDynamics.Leaf
