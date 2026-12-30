module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Products for quadratic interpolation nodes

The two short products below represent the factorial ratio in the proof of
Lemma 4. The recurrence only divides by positive factors.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Finset

def falling (k j : ℕ) : ℝ := ∏ i ∈ range j, ((k : ℝ) - i)

def rising (k j : ℕ) : ℝ := ∏ i ∈ range j, ((k : ℝ) + i + 1)

theorem rising_pos (k j : ℕ) : 0 < rising k j :=
  prod_pos fun _ _ => by positivity

theorem falling_pos {k j : ℕ} (hj : j ≤ k) : 0 < falling k j := by
  apply Finset.prod_pos
  intro i hi
  exact sub_pos.mpr (Nat.cast_lt.mpr ((mem_range.mp hi).trans_le hj))

theorem falling_le_rising {k j : ℕ} (hj : j ≤ k) : falling k j ≤ rising k j := by
  refine prod_le_prod₀ ?_ ?_
  · intro i hi
    exact sub_nonneg.mpr (Nat.cast_le.mpr ((mem_range.mp hi).le.trans hj))
  · intro i _
    linarith [Nat.cast_nonneg (α := ℝ) i]

theorem falling_shift (k j : ℕ) :
    falling (k + 1) (j + 1) = falling k j * ((k : ℝ) + 1) := by
  rw [falling, falling, prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub, Nat.cast_zero, sub_zero]

theorem falling_step (k j : ℕ) :
    falling (k + 1) j * ((k : ℝ) + 1 - j) = falling k j * ((k : ℝ) + 1) := by
  rw [← falling_shift]
  simp only [falling, prod_range_succ, Nat.cast_add, Nat.cast_one]

theorem rising_step (k j : ℕ) :
    rising k j * ((k : ℝ) + 1 + j) = rising (k + 1) j * ((k : ℝ) + 1) := by
  calc
    _ = rising k (j + 1) := by
      rw [rising, rising, prod_range_succ, add_right_comm (k : ℝ) 1]
    _ = _ := by
      rw [rising, rising, prod_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by ring

theorem falling_diagonal (k : ℕ) :
    falling k k = ∏ i ∈ range k, ((i : ℝ) + 1) := by
  induction k with
  | zero => simp [falling]
  | succ k ih => rw [falling_shift, ih, prod_range_succ]

/-- Absolute ratio from all positive square nodes other than `j`. -/
def squareRatio (k j : ℕ) : ℝ :=
  ∏ i ∈ range k, if i + 1 ≠ j then
    ((i : ℝ) + 1) ^ 2 / |(j : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2| else 1

theorem squareRatio_diagonal (m : ℕ) :
    squareRatio (m + 1) (m + 1) = 2 * falling (m + 1) (m + 1) / rising (m + 1) (m + 1) := by
  rw [squareRatio, prod_range_succ, ite_eq_right (not_not.mpr rfl), mul_one]
  have hprod :
      (∏ i ∈ range m, if i + 1 ≠ m + 1 then ((i : ℝ) + 1) ^ 2 /
        |((m + 1 : ℕ) : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2| else 1) =
        (falling m m * falling m m) / (falling m m * rising (m + 1) m) := by
    calc
      _ = ∏ i ∈ range m, (((i : ℝ) + 1) * (i + 1)) /
          (((m : ℝ) - i) * (((m + 1 : ℕ) : ℝ) + i + 1)) := by
        refine prod_congr rfl ?_
        intro i hi
        have hi' := mem_range.mp hi
        have hmi : (i : ℝ) < m := by exact_mod_cast hi'
        rw [ite_eq_left (by omega), Nat.cast_add, Nat.cast_one,
          abs_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) i]), sq_sub_sq, sq]
        congr 1
        ring
      _ = _ := by
        rw [prod_div_distrib, prod_mul_distrib, prod_mul_distrib, ← falling_diagonal]
        rfl
  rw [hprod, falling_shift]
  have hup : rising (m + 1) (m + 1) = rising (m + 1) m * (2 * ((m : ℝ) + 1)) := by
    rw [rising, prod_range_succ]
    simp only [rising, Nat.cast_add, Nat.cast_one]
    ring
  rw [hup]
  have hf := falling_pos (le_refl m)
  have hr := rising_pos (m + 1) m
  field_simp

theorem squareRatio_eq {k j : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    squareRatio k j = 2 * falling k j / rising k j := by
  induction k, hjk using Nat.le_induction with
  | base =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact squareRatio_diagonal m
  | succ k hk ih =>
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast hk
    have hdiff : 0 < (k : ℝ) + 1 - j := by linarith
    have hsum : 0 < (k : ℝ) + 1 + j := by positivity
    have hr := rising_pos k j
    have hr' := rising_pos (k + 1) j
    have hs : 0 < ((k : ℝ) + 1) ^ 2 - (j : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hstep : squareRatio (k + 1) j =
        squareRatio k j * (((k : ℝ) + 1) ^ 2 / (((k : ℝ) + 1 - j) * (k + 1 + j))) := by
      rw [squareRatio, prod_range_succ, ite_eq_left (by omega), abs_sub_comm,
        abs_of_pos hs, sq_sub_sq, mul_comm ((k : ℝ) + 1 + j)]
      rfl
    rw [hstep, ih]
    field_simp
    linear_combination
      (k + 1 : ℝ) * falling k j * (rising_step k j).symm -
      ((k : ℝ) + 1 + j) * rising k j * falling_step k j

theorem squareRatio_le_two {k j : ℕ} (hj : 0 < j) (hjk : j ≤ k) : squareRatio k j ≤ 2 := by
  rw [squareRatio_eq hj hjk, div_le_iff₀ (rising_pos _ _)]
  exact mul_le_mul_of_nonneg_left (falling_le_rising hjk) (by norm_num)

end CoulombDynamics.Partition
