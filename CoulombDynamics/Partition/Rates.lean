module

public import CoulombDynamics.Partition.Offspring
public import CoulombDynamics.Partition.TreeBounds

/-!
# Uniform exponential tolerance for all internal groups

The polynomial size of the largest palette is absorbed into the even
moment estimate at a fixed explicit crossover. This leaves one tolerance
for the three-call lemma on every level, independently of the parent size.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Real ColorWord
open scoped Matrix.Norms.L2Operator

variable {Q N : ℕ}

theorem fourth_power_absorbed (hQ : 128 ≤ Q) :
    2 ^ 17 * (Q : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ Q := by
  induction Q, hQ using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 128 ≤ (n : ℝ) := by exact_mod_cast hn
    have hs : (n : ℝ) + 1 ≤ 17 / 16 * n := by linarith
    rw [Nat.cast_add, Nat.cast_one, pow_succ (3 / 2 : ℝ)]
    calc
      _ ≤ 2 ^ 17 * (17 / 16 * (n : ℝ)) ^ 4 := by gcongr
      _ = 2 ^ 17 * (n : ℝ) ^ 4 * (17 / 16) ^ 4 := by ring
      _ ≤ _ := mul_le_mul ih (by norm_num) (by positivity) (by positivity)

theorem nodeAllowance_le (hQ : 128 ≤ Q) :
    nodeAllowance Q (maxColors Q) ≤ (1 / 2 : ℝ) ^ Q := by
  have hq : 1 ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hβ : (maxColors Q : ℝ) ≤ 8192 * (Q : ℝ) ^ 4 := by
    exact_mod_cast (maxColors_bounds (Q := Q) (by omega)).2
  have hc : 8 + 8 * (maxColors Q : ℝ) ≤ 2 ^ 17 * (Q : ℝ) ^ 4 := by
    linarith [one_le_pow₀ (n := 4) hq]
  have h₁ : (1 / 16 : ℝ) ^ Q ≤ (1 / 3 : ℝ) ^ Q :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₂ : 2 / (2 : ℝ) ^ (2 * Q) ≤ 2 * (1 / 3 : ℝ) ^ Q := by
    rw [pow_mul, div_eq_mul_inv, ← inv_pow]
    gcongr
    norm_num
  have h₃ := pow_le_pow_left₀ Load.rate_pos.le Load.rate_le Q
  calc
    nodeAllowance Q (maxColors Q) ≤
        4 * (1 / 3 : ℝ) ^ Q + 2 * (2 * (1 / 3 : ℝ) ^ Q +
          4 * maxColors Q * (1 / 3 : ℝ) ^ Q) := by
      unfold nodeAllowance
      gcongr
    _ = (8 + 8 * (maxColors Q : ℝ)) * (1 / 3 : ℝ) ^ Q := by ring
    _ ≤ (3 / 2 : ℝ) ^ Q * (1 / 3 : ℝ) ^ Q :=
      mul_le_mul_of_nonneg_right (hc.trans (fourth_power_absorbed hQ)) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

theorem twice_le_pow (Q : ℕ) : 2 * Q ≤ 2 ^ Q := by
  cases Q with
  | zero => decide
  | succ Q =>
    rw [pow_succ, Nat.mul_comm 2]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)

theorem nodeAllowance_slack (hQ : 128 ≤ Q) :
    nodeAllowance Q (maxColors Q) ≤ 1 / (2 * Q) := by
  refine (nodeAllowance_le hQ).trans ?_
  rw [div_pow, one_pow]
  have hp : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast twice_le_pow Q)

theorem nodeAllowance_exp (hQ : 128 ≤ Q) :
    nodeAllowance Q (maxColors Q) ≤ exp (-(Q : ℝ) / 4) := by
  refine (nodeAllowance_le hQ).trans ?_
  rw [show -(Q : ℝ) / 4 = Q * (-(1 : ℝ) / 4) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 : ℝ) / 4)]) _

theorem packed_rate (hQ : 128 ≤ Q) (hN : 0 < N) :
    4 * N * nodeAllowance Q (maxColors Q) + 6 * exp (-(Q : ℝ) / 4) ≤
      10 * N * exp (-(Q : ℝ) / 4) := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  linarith [mul_le_mul_of_nonneg_left (nodeAllowance_exp hQ) (show 0 ≤ (N : ℝ) by positivity),
    mul_le_mul_of_nonneg_right hn (exp_pos (-(Q : ℝ) / 4)).le]

end CoulombDynamics.Partition
