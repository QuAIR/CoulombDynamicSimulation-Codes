module

public import CoulombDynamics.Partition.Mass
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds after interpolation and truncation

The exponent threshold enters only through `32^q ≤ L^r`. This includes
the logarithmic ceiling and allows the tree to use integer choices directly.
The remainder uses twice the truncation degree and a square root, so no
unexpanded random propagator enters the combinatorial count.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Real
open scoped Classical Nat

/-- Normalized parameters for one extrapolated time interval. -/
structure Regime (slots q r : ℕ) (ξ β L T : ℝ) : Prop where
  order : 4 ≤ q
  width : 0 < slots
  density : 0 ≤ ξ
  small : ξ ≤ 1 / 256
  colors : q ≤ β
  penalty : 1 ≤ L
  scale : 4 * q * L * β ≤ (slots : ℝ)
  threshold : (32 : ℝ) ^ q ≤ L ^ r
  time : 0 ≤ T
  duration : T ≤ radius q β / 64

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {slots b q r k : ℕ} {ξ β L T : ℝ}

/-- The portion not guaranteed to be reproduced by the interpolation. -/
def tailMass (I V : Type*) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (slots : ℕ) (ξ : ℝ) (b r : ℕ) [NeZero b] : ℝ :=
  ∑ e : I → Edge V with r ≤ excess e univ, weighted slots ξ 1 b e

theorem tail_nonneg (I V : Type*) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (slots : ℕ) (hξ : 0 ≤ ξ) (b r : ℕ) [NeZero b] :
    0 ≤ tailMass I V slots ξ b r :=
  sum_nonneg fun _ _ => weighted_nonneg _ hξ zero_le_one _ _

theorem Regime.positive (h : Regime slots q r ξ β L T) : 0 < q :=
  lt_of_lt_of_le (by decide) h.order

theorem Regime.positive_colors (h : Regime slots q r ξ β L T) : 0 < β :=
  (Nat.cast_pos.mpr h.positive).trans_le h.colors

theorem Regime.cut (h : Regime slots q r ξ β L T) : 0 < r := by
  by_contra! h0
  have he := h.threshold
  rw [show r = 0 by omega, pow_zero] at he
  exact (one_lt_pow₀ (by norm_num : (1 : ℝ) < 32) h.positive.ne').not_ge he

theorem Regime.penalized [NeZero b] (h : Regime slots q r ξ β L T) :
    tailMass I V slots ξ b r * 32 ^ q ≤ mass I V slots ξ L b := by
  rw [tailMass, sum_mul]
  refine (sum_le_sum (g := weighted slots ξ L b) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => weighted_nonneg _ h.density (zero_le_one.trans h.penalty) _ _))
  intro e he
  have hp := h.threshold.trans (pow_le_pow_right₀ h.penalty (mem_filter.mp he).2)
  refine (mul_le_mul_of_nonneg_left hp (weighted_nonneg _ h.density zero_le_one _ e)).trans_eq ?_
  unfold weighted
  rw [one_pow]
  ring

/-- The degree-`k` coefficient after inserting the time interval. -/
theorem Regime.scaled_mass [NeZero b] (h : Regime slots q r ξ β L T)
    (hs : Fintype.card V ≤ slots) (hb : b ≤ β)
    (hi : Fintype.card I = k) (hk : k ≤ 2 * q) :
    mass I V slots ξ L b * T ^ k ≤ k ! * exp ((q : ℝ) / 2) * (1 / 64) ^ k := by
  have hm := mass_radius (I := I) hs h.width h.density h.small hb
    (zero_le_one.trans h.penalty) h.positive h.colors (hi.le.trans hk) h.scale
  rw [hi] at hm
  have ht : T ≤ radius q β * (1 / 64) := by simpa [div_eq_mul_inv] using h.duration
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.time ht k)
    (mass_nonneg I V _ h.density (zero_le_one.trans h.penalty) b)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

/-- A scalar allowance for a single low-order Dyson coefficient. -/
def allowance (q k : ℕ) := exp ((q : ℝ) / 2) * (1 / 64) ^ k / 32 ^ q

theorem Regime.scaled_tail [NeZero b] (h : Regime slots q r ξ β L T)
    (hs : Fintype.card V ≤ slots) (hb : b ≤ β)
    (hi : Fintype.card I = k) (hk : k ≤ 2 * q) :
    tailMass I V slots ξ b r * (T ^ k / k !) ≤ allowance q k := by
  have hm := h.scaled_mass hs hb hi hk
  have ht := (mul_le_mul_of_nonneg_right (h.penalized (I := I) (V := V) (b := b))
    (pow_nonneg h.time k)).trans hm
  rw [allowance, le_div_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  convert ht using 1 <;> ring

theorem exp_half_le (q : ℕ) : exp ((q : ℝ) / 2) ≤ (7 / 4) ^ q := by
  have he : exp (1 / 2) ≤ 7 / 4 := by
    have h2 : exp (1 / 2) ^ 2 = exp 1 := by rw [sq, ← exp_add]; norm_num
    nlinarith [exp_one_lt_three]
  rw [show (q : ℝ) / 2 = q * (1 / 2 : ℝ) by ring, exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le he q

theorem allowance_sum (hq : 0 < q) :
    ∑ k ∈ range q, allowance q k ≤ (1 / 16) ^ q := by
  have hg := geometric (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num)
    (show 1 ≤ (8 / 7 : ℝ) * (1 - 1 / 64) by norm_num) q
  have hp : (8 / 7 : ℝ) ≤ (8 / 7 : ℝ) ^ q := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8 / 7) hq
  unfold allowance
  rw [← sum_div, ← mul_sum]
  refine (div_le_div_of_nonneg_right (mul_le_mul (exp_half_le q) (hg.trans hp)
    (sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)).trans_eq ?_
  rw [← mul_pow, ← div_pow]
  norm_num

theorem double_factorial_bound (q : ℕ) :
    ((2 * q) ! : ℝ) ≤ (4 : ℝ) ^ q * (q ! : ℝ) ^ 2 := by
  have h : (2 * q) ! ≤ 4 ^ q * (q !) ^ 2 := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show q ≤ 2 * q by omega),
      show 2 * q - q = q by omega, mul_assoc, ← sq]
    exact Nat.mul_le_mul_right _ (Nat.centralBinom_le_four_pow q)
  exact_mod_cast h

/-- The integrated unexpanded remainder after eliminating the final unitary. -/
theorem Regime.remainder [NeZero b] (h : Regime slots q r ξ β L T)
    (hs : Fintype.card V ≤ slots) (hb : b ≤ β) (hi : Fintype.card I = 2 * q) :
    √(mass I V slots ξ L b) * (T ^ q / q !) ≤ (1 / 16) ^ q := by
  have hm := h.scaled_mass hs hb hi le_rfl
  have he := (exp_half_le q).trans (pow_le_pow_left₀ (by norm_num)
    (by norm_num : (7 / 4 : ℝ) ≤ 4) _)
  have hd := mul_le_mul (double_factorial_bound q) he (exp_pos _).le (by positivity)
  have hsq := hm.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have h0 := mass_nonneg I V slots h.density (zero_le_one.trans h.penalty) b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt h0, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity),
    ← pow_mul, Nat.mul_comm q 2]
  refine hsq.trans_eq ?_
  rw [← pow_mul (1 / 16 : ℝ), Nat.mul_comm q 2, pow_mul, pow_mul]
  calc
    _ = (4 * 4 * (1 / 64 : ℝ) ^ 2) ^ q * (q ! : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow]
      ring
    _ = _ := by norm_num

end CoulombDynamics.Partition.ColorWord
