module

public import CoulombDynamics.Partition.SquareNodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Color interpolation

The node of index zero is exceptional. For the remaining nodes use the ratio
of short products from `SquareNodes`. Bounding the first coefficient by exact
reproduction of constants avoids a separate infinite-product estimate.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Finset Polynomial

/-- Palette sizes for the arithmetic interpolation circuit. -/
def colorNode (B A : ℕ) : ℕ → ℕ
  | 0 => B
  | j + 1 => B * A * (j + 1) ^ 2

/-- A real evaluation node with its exact integer palette size. -/
def node (B A j : ℕ) : ℝ := colorNode B A j

theorem node_zero (B A : ℕ) : node B A 0 = B := rfl

theorem node_succ (B A j : ℕ) :
    node B A (j + 1) = (B : ℝ) * A * ((j : ℝ) + 1) ^ 2 := by
  simp [node, colorNode]

theorem node_strict {B A : ℕ} (hb : 2 ≤ B) (ha : 2 ≤ A) : StrictMono (node B A) := by
  have hb' : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have ha' : 1 < (A : ℝ) := by exact_mod_cast (show 1 < A by omega)
  apply strictMono_nat_of_lt_succ
  intro j
  cases j with
  | zero =>
    rw [node_zero, node_succ]
    simpa using (lt_mul_of_one_lt_right hb' ha')
  | succ j =>
    rw [node_succ, node_succ, Nat.cast_add, Nat.cast_one]
    exact mul_lt_mul_of_pos_left (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)

/-- Lagrange weight at one with node count `K`. -/
def weight (B A K j : ℕ) : ℝ :=
  ∏ i ∈ range K, if i ≠ j then (1 - node B A i) / (node B A j - node B A i) else 1

theorem weight_eq_basis (B A K j : ℕ) :
    weight B A K j = (Lagrange.basis (range K) (node B A) j).eval 1 := by
  have he : (range K).erase j = (range K).filter (· ≠ j) := by ext; simp [and_comm]
  rw [weight, Lagrange.basis, he, eval_prod, prod_filter]
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, div_eq_mul_inv,
    mul_comm]

theorem extrapolate_polynomial {B A K : ℕ} (hb : 2 ≤ B) (ha : 2 ≤ A) (P : ℝ[X])
    (hP : P.degree < K) :
    (∑ j ∈ range K, weight B A K j * P.eval (node B A j)) = P.eval 1 := by
  have h := Lagrange.eq_interpolate (f := P) ((node_strict hb ha).injective.injOn
    (s := (↑(range K) : Set ℕ))) (by simpa using hP)
  have he := congrArg (Polynomial.eval 1) h
  rw [Lagrange.interpolate_apply, eval_finsetSum] at he
  rw [he]
  exact sum_congr rfl fun i _ => by rw [weight_eq_basis, eval_mul, eval_C, mul_comm]

theorem weight_sum {B A K : ℕ} (hb : 2 ≤ B) (ha : 2 ≤ A) (hk : 0 < K) :
    ∑ j ∈ range K, weight B A K j = 1 := by
  simpa using extrapolate_polynomial (K := K) hb ha 1 (by simp [hk])

/-- The first factor in a positive-index weight. -/
theorem initial_ratio (b u : ℝ) (hb : 1 ≤ b) (hu : 2 ≤ u) :
    |(1 - b) / (b * u - b)| ≤ 2 / u := by
  have hbu : 0 < b * u - b := by nlinarith
  rw [abs_div, abs_of_nonpos (by linarith : 1 - b ≤ 0), abs_of_pos hbu,
    div_le_div_iff₀ hbu (by linarith)]
  nlinarith

/-- The scale cancels on all other positive nodes. -/
theorem positive_ratio (c x y : ℝ) (hc : 0 < c) (hx : 1 ≤ c * x) :
    |(1 - c * x) / (c * y - c * x)| ≤ x / |y - x| := by
  rw [abs_div, abs_of_nonpos (by linarith : 1 - c * x ≤ 0), ← mul_sub, abs_mul,
    abs_of_pos hc, div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  rw [div_le_iff₀ hc]
  linarith

theorem weight_pos_le {B A k j : ℕ} (hb : 2 ≤ B) (ha : 2 ≤ A) (hj : j < k) :
    |weight B A (k + 1) (j + 1)| ≤ 4 / ((A : ℝ) * ((j : ℝ) + 1) ^ 2) := by
  have hb' : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have ha' : 2 ≤ (A : ℝ) := by exact_mod_cast ha
  have hba : 1 ≤ (B : ℝ) * A := by nlinarith
  have hsq (i : ℕ) : 1 ≤ ((i : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hnode (i : ℕ) : 1 ≤ node B A (i + 1) := by
    rw [node_succ]
    exact one_le_mul_of_one_le_of_one_le hba (hsq i)
  have hj' : 2 ≤ (A : ℝ) * ((j : ℝ) + 1) ^ 2 := by nlinarith [hsq j]
  rw [weight, prod_range_succ', abs_mul, abs_prod, ite_eq_left (by omega), node_zero]
  calc
    _ ≤ squareRatio k (j + 1) * (2 / ((A : ℝ) * ((j : ℝ) + 1) ^ 2)) := by
      refine mul_le_mul ?_ ?_ (abs_nonneg _) ?_
      · apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
        intro i _
        split
        · rw [node_succ, node_succ, Nat.cast_add, Nat.cast_one]
          exact positive_ratio _ _ _ (by positivity) (by rw [← node_succ]; exact hnode i)
        · simp
      · rw [node_succ, mul_assoc]
        exact initial_ratio _ _ hb' hj'
      · apply Finset.prod_nonneg
        intro i _
        split <;> positivity
    _ ≤ 2 * (2 / ((A : ℝ) * ((j : ℝ) + 1) ^ 2)) :=
      mul_le_mul_of_nonneg_right (squareRatio_le_two (Nat.succ_pos j) hj) (by positivity)
    _ = _ := by ring

/-- Finite square summation by telescoping, with the endpoint retained. -/
theorem reciprocal_squares (k : ℕ) :
    (∑ i ∈ range k, 1 / ((i : ℝ) + 1) ^ 2) ≤ 2 - 2 / ((k : ℝ) + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem weight_tail {B A : ℕ} (hb : 2 ≤ B) (ha : 2 ≤ A) (k : ℕ) :
    (∑ i ∈ range k, |weight B A (k + 1) (i + 1)|) ≤ 8 / (A : ℝ) := by
  have ha' : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  calc
    _ ≤ ∑ i ∈ range k, 4 / (A : ℝ) * (1 / ((i : ℝ) + 1) ^ 2) := by
      refine sum_le_sum fun i hi => (weight_pos_le hb ha (mem_range.mp hi)).trans_eq ?_
      rw [div_mul_eq_div_div]
      ring
    _ = 4 / (A : ℝ) * ∑ i ∈ range k, 1 / ((i : ℝ) + 1) ^ 2 := by rw [mul_sum]
    _ ≤ 4 / (A : ℝ) * 2 := mul_le_mul_of_nonneg_left
      ((reciprocal_squares k).trans (sub_le_self _ (by positivity))) (by positivity)
    _ = _ := by ring

/-- Total variation estimate in `eq:inter`. In particular `A = 64 r²` gives
the advertised `1 + 1/(4r²)` bound. -/
theorem weight_variation {B A K : ℕ} (hb : 2 ≤ B) (ha : 2 ≤ A) (hk : 0 < K) :
    (∑ i ∈ range K, |weight B A K i|) ≤ 1 + 16 / (A : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hc := weight_sum hb ha hk
  rw [sum_range_succ'] at hc ⊢
  have ht := weight_tail hb ha k
  have htr := Finset.abs_sum_le_sum_abs (fun i => weight B A (k + 1) (i + 1)) (range k)
  have h0 : |weight B A (k + 1) 0| ≤
      1 + |∑ i ∈ range k, weight B A (k + 1) (i + 1)| := by
    rw [eq_sub_of_add_eq' hc]
    simpa using abs_sub (1 : ℝ) (∑ i ∈ range k, weight B A (k + 1) (i + 1))
  rw [show 16 / (A : ℝ) = 8 / (A : ℝ) + 8 / (A : ℝ) by ring]
  linarith

end CoulombDynamics.Partition
