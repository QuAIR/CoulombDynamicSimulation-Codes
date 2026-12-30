module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two collisions with a shared color seed

These small exact cases distinguish independent new matches from a repeated
edge. They hold at every positive palette size, including a single color.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Finset

variable {b : ℕ}

/-- Centered monochromatic indicator for one pair. -/
def pairWeight (x y : Fin b) : ℝ := (if x = y then (b : ℝ) else 0) - 1

theorem pair_centered (x : Fin b) : ∑ y, pairWeight x y = 0 := by
  simp [pairWeight, sum_sub_distrib]

theorem pair_square (x : Fin b) : ∑ y, pairWeight x y ^ 2 = (b : ℝ) * (b - 1) := by
  have h (y : Fin b) : pairWeight x y ^ 2 = (if x = y then (b : ℝ) ^ 2 - 2 * b else 0) + 1 := by
    unfold pairWeight
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib]
  simp
  ring

/-- Repeating an edge gives the centered second moment `b - 1`. -/
theorem repeated_pair (hb : 0 < b) :
    (∑ x : Fin b, ∑ y, pairWeight x y ^ 2) / (b : ℝ) ^ 2 = b - 1 := by
  simp only [pair_square, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- A chain of two different edges gives zero. -/
theorem adjacent_pairs (b : ℕ) :
    (∑ x : Fin b, ∑ y, ∑ z, pairWeight x y * pairWeight y z) / (b : ℝ) ^ 3 = 0 := by
  simp only [← Finset.mul_sum, pair_centered, mul_zero, sum_const_zero, zero_div]

end CoulombDynamics.Partition
