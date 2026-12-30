module

public import CoulombDynamics.Partition.Reservations
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A static three-call tree

The first three levels use full arrays. Below those levels a static array of
fewer than `Q^3` slots cannot have any internal item by the width invariant.
A forward child is run twice, with the inverse child in between. Work space is
reused whereas both gate counts and sequential depths add.
-/

@[expose] public section

namespace CoulombDynamics.Partition

/-- A shared description of the two equal-size forward subtrees. -/
inductive Schedule where
  | terminal (slots : ℕ)
  | split (slots : ℕ) (forward inverse : Schedule)
  deriving Repr

namespace Schedule

def slots : Schedule → ℕ
  | terminal S => S
  | split S _ _ => S

/-- Total number of slot visits, with multiplicities. -/
def volume : Schedule → ℕ
  | terminal S => S
  | split S F I => S + 2 * F.volume + I.volume

/-- Simultaneous allocations on the live recursion stack. -/
def stackSlots : Schedule → ℕ
  | terminal S => S
  | split S F I => S + max F.stackSlots I.stackSlots

/-- Number of local processing stages on the serial call schedule. -/
def visits : Schedule → ℕ
  | terminal _ => 1
  | split _ F I => 1 + 2 * F.visits + I.visits

/-- The number of slots visited at a given distance from the root. -/
def level : Schedule → ℕ → ℕ
  | terminal S, 0 => S
  | terminal _, _ + 1 => 0
  | split S _ _, 0 => S
  | split _ F I, n + 1 => 2 * F.level n + I.level n

theorem level_zero (A : Schedule) : A.level 0 = A.slots := by cases A <;> rfl

/-- A child keeps the complete table while there are full-width levels left. -/
def nextF (Q warm S : ℕ) : ℕ := if warm = 0 then forwardWidth Q S else S
def nextI (Q warm S : ℕ) : ℕ := if warm = 0 then inverseWidth Q S else S

/-- Build a layout independent of all quantum controls. The bound `d` is the
remaining number of splits, and `warm` counts the initial uncompressed levels. -/
def build (Q : ℕ) : ℕ → ℕ → ℕ → Schedule
  | 0, _, S => terminal S
  | d + 1, warm, S =>
    if warm = 0 ∧ S < Q ^ 3 then terminal S
    else split S (build Q d (warm - 1) (nextF Q warm S))
      (build Q d (warm - 1) (nextI Q warm S))

@[simp] theorem build_slots (Q d warm S : ℕ) : (build Q d warm S).slots = S := by
  cases d with
  | zero => rfl
  | succ d => rw [build]; split <;> rfl

theorem nextF_le (Q warm S : ℕ) : nextF Q warm S ≤ S := by
  rw [nextF]
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem nextI_le (Q warm S : ℕ) : nextI Q warm S ≤ S := by
  rw [nextI]
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem stackSlots_le (Q d warm S : ℕ) :
    (build Q d warm S).stackSlots ≤ (d + 1) * S := by
  induction d generalizing warm S with
  | zero => simp [build, stackSlots]
  | succ d ih =>
    rw [build]
    split
    · rw [stackSlots]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · rw [stackSlots, Nat.succ_mul (d + 1), Nat.add_comm _ S]
      refine Nat.add_le_add_left (max_le ?_ ?_) _
      · exact (ih _ _).trans (Nat.mul_le_mul_left _ (nextF_le _ _ _))
      · exact (ih _ _).trans (Nat.mul_le_mul_left _ (nextI_le _ _ _))

theorem visits_le (Q d warm S : ℕ) : 2 * (build Q d warm S).visits + 1 ≤ 3 ^ (d + 1) := by
  induction d generalizing warm S with
  | zero => simp [build, visits]
  | succ d ih =>
    rw [build]
    split
    · rw [visits]
      exact (show 2 * 1 + 1 = 3 ^ 1 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [visits, pow_succ]
      have hf := ih (warm - 1) (nextF Q warm S)
      have hi := ih (warm - 1) (nextI Q warm S)
      omega

theorem level_vanishes (Q d warm S n : ℕ) (hn : d < n) :
    (build Q d warm S).level n = 0 := by
  induction d generalizing warm S n with
  | zero => cases n with
    | zero => omega
    | succ n => rfl
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [build]
      split
      · rfl
      · rw [level, ih _ _ n (by omega), ih _ _ n (by omega), mul_zero, add_zero]

theorem volume_eq_sum (Q d warm S : ℕ) :
    (build Q d warm S).volume =
      ∑ n ∈ Finset.range (d + 1), (build Q d warm S).level n := by
  induction d generalizing warm S with
  | zero => simp [build, volume, level]
  | succ d ih =>
    rw [Finset.sum_range_succ', level_zero, build_slots, build]
    split
    · simp [volume, level]
    · simp only [volume, level, ih, Finset.sum_add_distrib, ← Finset.mul_sum]
      omega

noncomputable section

def growth (Q : ℕ) : ℝ := 1 + 6 / (Q : ℝ)

theorem growth_ge_one (Q : ℕ) : 1 ≤ growth Q := le_add_of_nonneg_right (by positivity)

theorem next_sum {Q warm S : ℕ} (hq : 2 ≤ Q) (h : ¬ (warm = 0 ∧ S < Q ^ 3)) :
    (3 : ℝ) ^ (warm - 1) * (2 * nextF Q warm S + nextI Q warm S) ≤
      (3 : ℝ) ^ warm * growth Q * S := by
  cases warm with
  | zero =>
    simp only [nextF, nextI, ite_true, Nat.zero_sub, pow_zero, one_mul]
    exact reserved_sum_large hq (by omega)
  | succ k =>
    simp only [nextF, nextI, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    calc
      _ = (3 : ℝ) ^ (k + 1) * 1 * S := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr; exact growth_ge_one _

/-- The factor of 27 occurs once in this bound, irrespective of tree depth. -/
theorem level_le {Q : ℕ} (hq : 2 ≤ Q) (d warm S n : ℕ) :
    ((build Q d warm S).level n : ℝ) ≤ (3 : ℝ) ^ warm * growth Q ^ n * S := by
  have hg : 0 ≤ growth Q := zero_le_one.trans (growth_ge_one Q)
  induction d generalizing warm S n with
  | zero =>
    cases n with
    | zero =>
      rw [level_zero, build_slots, pow_zero, mul_one]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    | succ n => simp only [build, level, Nat.cast_zero]; positivity
  | succ d ih =>
    cases n with
    | zero =>
      rw [level_zero, build_slots, pow_zero, mul_one]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    | succ n =>
      rw [build]
      split
      · rw [level, Nat.cast_zero]; positivity
      · rename_i h
        rw [level, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        refine (add_le_add (mul_le_mul_of_nonneg_left (ih _ _ n) (by norm_num)) (ih _ _ n)).trans ?_
        rw [pow_succ]
        convert mul_le_mul_of_nonneg_right (next_sum hq h) (pow_nonneg hg n) using 1 <;> ring

theorem volume_le {Q : ℕ} (hq : 2 ≤ Q) (d warm S : ℕ) :
    ((build Q d warm S).volume : ℝ) ≤
      ((d : ℝ) + 1) * ((3 : ℝ) ^ warm * growth Q ^ d * S) := by
  rw [volume_eq_sum, Nat.cast_sum]
  calc
    _ ≤ ∑ _n ∈ Finset.range (d + 1), ((3 : ℝ) ^ warm * growth Q ^ d * S) := by
      apply Finset.sum_le_sum
      intro n hn
      refine (level_le hq d warm S n).trans ?_
      gcongr
      · exact growth_ge_one _
      · exact Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    _ = _ := by simp

/-- Exponential majorant with no dependence on the table size when `d ≤ c Q`. -/
theorem growth_pow_le {Q d : ℕ} (hQ : 0 < Q) {c : ℝ} (hd : (d : ℝ) ≤ c * Q) :
    growth Q ^ d ≤ Real.exp (6 * c) := by
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  calc
    _ ≤ Real.exp (6 / (Q : ℝ)) ^ d := by
      apply pow_le_pow_left₀ (zero_le_one.trans (growth_ge_one Q))
      simpa [growth, add_comm] using Real.add_one_le_exp (6 / (Q : ℝ))
    _ = Real.exp ((d : ℝ) * (6 / (Q : ℝ))) := (Real.exp_natCast_mul _ _).symm
    _ ≤ _ := by
      rw [Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ hq]
      linarith

end

end Schedule

/-- Upper bound on the number of splits on any descending branch. -/
def treeDepth (Q N : ℕ) : ℕ := Nat.log (32 * Q) (2 * N) + 1

/-- Full initial allocation with three warm levels. -/
def tree (Q N : ℕ) := Schedule.build Q (treeDepth Q N) 3 (2 * N)

theorem tree_depth_limit {Q N : ℕ} (hq : 0 < Q) :
    2 * N < (32 * Q) ^ treeDepth Q N := Nat.lt_pow_succ_log_self (by omega) _

theorem tree_depth_real (Q N : ℕ) :
    (treeDepth Q N : ℝ) ≤ 1 + Real.logb (32 * Q) (2 * N) := by
  rw [treeDepth, Nat.cast_add, Nat.cast_one, add_comm]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    add_le_add_right (Real.natLog_le_logb (2 * N) (32 * Q)) 1

end CoulombDynamics.Partition
