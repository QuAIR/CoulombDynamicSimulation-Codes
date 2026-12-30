module

public import CoulombDynamics.Returns.Consequences.Clocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The shrinking-error example at arbitrary particle count

The ceiling is retained. There is no restriction to perfect powers
and the cutoff may be realized at any admissible side length.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Short

open Model

variable {n m g n₀ : ℕ} {P : Parameters} {D ε₀ : ℝ}

def count (n : ℕ) : ℕ := ⌈(n:ℝ)^(5/2:ℝ)⌉₊
def gap (n : ℕ) : ℝ := 1 / (count n:ℝ)
def coefficient (D : ℝ) : ℝ := max (Real.sqrt (2*D)) (2*D)
def start (n₀ : ℕ) (D ε₀ : ℝ) : ℕ :=
  max n₀ (max ⌈(2*coefficient D)^6⌉₊ ⌈1/ε₀⌉₊)

theorem count_bounds (hn : 1 ≤ n) :
    (n:ℝ)^(5/2:ℝ) ≤ (count n:ℝ) ∧ (count n:ℝ) ≤ 2*(n:ℝ)^(5/2:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 5/2)
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩

theorem count_pos (hn : 1 ≤ n) : 1 ≤ count n :=
  Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) (count_bounds hn).1)

theorem duration (hn : 1 ≤ n) : (count n:ℝ) * gap n = 1 := by
  have := count_pos hn
  unfold gap
  field_simp

theorem gap_bounds (hn : 1 ≤ n) :
    (n:ℝ)^(-5/2:ℝ)/2 ≤ gap n ∧ gap n ≤ (n:ℝ)^(-5/2:ℝ) := by
  have := count_pos hn
  have hp : 0 < (n:ℝ) := by positivity
  obtain ⟨h₁,h₂⟩ := count_bounds hn
  rw [gap,show (-5/2:ℝ) = -(5/2:ℝ) by ring,Real.rpow_neg hp.le,← one_div,
    div_div]
  constructor
  · convert one_div_le_one_div_of_le (by positivity) h₂ using 1
    ring
  exact one_div_le_one_div_of_le (by positivity) h₁

theorem total_bounds (hn : 1 ≤ n) :
    (n:ℝ)^(7/2:ℝ) ≤ (n:ℝ)*count n ∧ (n:ℝ)*count n ≤ 2*(n:ℝ)^(7/2:ℝ) := by
  have hp : 0 < (n:ℝ) := by positivity
  have h : (n:ℝ)^(7/2:ℝ) = (n:ℝ)*(n:ℝ)^(5/2:ℝ) := by
    rw [show (7/2:ℝ) = 1+5/2 by norm_num,Real.rpow_add hp,Real.rpow_one]
  rw [h,mul_left_comm (2:ℝ) (n:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left (count_bounds hn).1 hp.le,
    mul_le_mul_of_nonneg_left (count_bounds hn).2 hp.le⟩

theorem clocks (hn : 2 ≤ n) :
    gap n < detection n n ∧ detection n n ≤ algorithm n n ∧
    algorithm n n = (n:ℝ)^(-(2:ℝ)) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  refine ⟨?_,detection_le_algorithm (by omega) hp,?_⟩
  · refine (gap_bounds (by omega : 1 ≤ n)).2.trans_lt ?_
    apply lt_of_lt_of_le _ (le_max_left _ _)
    rw [div_eq_mul_inv _ (n:ℝ),← Real.rpow_neg_one,← Real.rpow_add hp]
    exact Real.rpow_lt_rpow_of_exponent_lt hn' (by norm_num)
  rw [algorithm,min_self,Real.rpow_neg hp.le,Real.rpow_two,pow_two,one_div]

theorem threshold (hn : 1 ≤ n) (hD : 0 < D) :
    spacing n n (2*D*(1/(n:ℝ))) ≤ coefficient D * (n:ℝ)^(-8/3:ℝ) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [spacing,max_le_iff]
  constructor
  · have hq : (n:ℝ)^(-(1/2:ℝ)) * (n:ℝ)^(-7/6:ℝ) / n = (n:ℝ)^(-8/3:ℝ) := by
      rw [← Real.rpow_add hp,div_eq_mul_inv,← Real.rpow_neg_one,← Real.rpow_add hp]
      norm_num
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2*D),one_div,Real.sqrt_inv,
      Real.sqrt_eq_rpow (n:ℝ),← Real.rpow_neg hp.le,mul_assoc, mul_div_assoc,hq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) (one_div_le_one_div_of_le (by norm_num) hn' |>.trans
      (by norm_num))).trans (le_max_right _ _)) (by positivity)

theorem large (hn : start n₀ D ε₀ ≤ n) (hD : 0 < D) (he : 0 < ε₀) (h₀ : 2 ≤ n₀) :
    n₀ ≤ n ∧ 1/(n:ℝ) ≤ ε₀ ∧ coefficient D * (n:ℝ)^(-8/3:ℝ) ≤ gap n := by
  obtain ⟨hs,hr⟩ := max_le_iff.mp hn
  obtain ⟨hc,ht⟩ := max_le_iff.mp hr
  have hnp : 1 ≤ n := by omega
  have hp : 0 < (n:ℝ) := by positivity
  have hb : 0 < coefficient D := lt_of_lt_of_le (by positivity : (0:ℝ) < 2*D) (le_max_right _ _)
  refine ⟨hs,?_,?_⟩
  · rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ he).mp (Nat.ceil_le.mp ht)
  have h := Real.rpow_le_rpow (by positivity) (Nat.ceil_le.mp hc) (by norm_num : (0:ℝ) ≤ 1/6)
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2*coefficient D)] at h
  norm_num at h
  refine le_trans ?_ (gap_bounds hnp).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ (2:ℝ),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (n:ℝ)^(-8/3:ℝ))).trans_eq ?_
  rw [← Real.rpow_add hp]
  norm_num

theorem packed (hn : 1 ≤ n) (hg : 1 ≤ g) (hΛ : P.cutoff m = n) :
    1 ≤ m ∧ 2*n ≤ g*modes m := by
  have hn' : (n:ℝ) ≤ m := by
    rw [← hΛ,Parameters.cutoff]
    exact div_le_self (by positivity) P.side_ge
  have h : n ≤ m := by exact_mod_cast hn'
  have h' : 2*m+1 ≤ modes m := by
    unfold modes
    simpa using Nat.pow_le_pow_right (show 0 < 2*m+1 by omega) (show 1 ≤ 3 by decide)
  exact ⟨hn.trans h,(show 2*n ≤ modes m by omega).trans (Nat.le_mul_of_pos_left _ hg)⟩

end CoulombDynamics.Returns.Short
