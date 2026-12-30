module

public import CoulombDynamics.Returns.Idle

/-!
# The sixth-power family and its two clocks

Write n = s⁶, ℓ = s² and m = s¹¹. A cluster contains s³ outputs,
of which the last s³−1 are separated by a common small gap.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Example

open Execution Model

variable {s g : ℕ} {P : Parameters}

def period (s : ℕ) : ℝ := 1/(s:ℝ)^12
def uniformGap (s : ℕ) : ℝ := 1/(s:ℝ)^15
def span (s : ℕ) : ℝ := 1/(s:ℝ)^30
def count (s : ℕ) := s^3-1
def smallGap (s : ℕ) : ℝ := span s / count s
def uniform (s : ℕ) := List.replicate (s^15) (uniformGap s)
def blocks (s : ℕ) := repeatBlock (cluster (period s) (smallGap s) (count s)) (s^12)

theorem scale_pos (hs : 2 ≤ s) : (1:ℝ) < s := by exact_mod_cast (show 1 < s from hs)

theorem count_pos (hs : 2 ≤ s) : 0 < count s := by
  have h := Nat.pow_le_pow_left hs 3
  unfold count
  omega

theorem count_add_one (hs : 2 ≤ s) : count s + 1 = s^3 := by
  have := count_pos hs
  unfold count at *
  omega

theorem packing (hs : 2 ≤ s) (hg : 1 ≤ g) : 2*s^6 ≤ g*modes (s^11) := by
  have h : s^6 ≤ s^11 := Nat.pow_le_pow_right (by omega) (by decide)
  have h' : 2*s^11+1 ≤ modes (s^11) := by
    unfold modes
    simpa using Nat.pow_le_pow_right (show 0 < 2*s^11+1 by omega) (show 1 ≤ 3 by decide)
  exact (le_trans (by omega : 2*s^6 ≤ 2*s^11+1) h').trans (Nat.le_mul_of_pos_left _ hg)

theorem cutoff (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2) : P.cutoff (s^11) = (s:ℝ)^9 := by
  have h : 0 < (s:ℝ) := by positivity
  rw [Parameters.cutoff,hp,Nat.cast_pow]
  field_simp

theorem detect (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2) :
    detection (s^6) (P.cutoff (s^11)) = 1/(s:ℝ)^16 := by
  have h : 0 < (s:ℝ) := by positivity
  rw [detection, cutoff hs hp, Nat.cast_pow, ← Real.rpow_natCast_mul h.le,
    ← Real.rpow_natCast_mul h.le]
  rw [show (↑(6:ℕ):ℝ)*(-7/6) = -(↑(7:ℕ):ℝ) by norm_num,
    show (↑(6:ℕ):ℝ)*(-8/3) = -(↑(16:ℕ):ℝ) by norm_num, Real.rpow_neg h.le,
    Real.rpow_neg h.le, Real.rpow_natCast, Real.rpow_natCast]
  rw [show ((s:ℝ)^7)⁻¹ / (s:ℝ)^9 = 1/(s:ℝ)^16 by field_simp, one_div, max_self]

theorem algo (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2) :
    algorithm (s^6) (P.cutoff (s^11)) = period s := by
  have h : (s:ℝ)^6 ≤ (s:ℝ)^9 := pow_le_pow_right₀ (scale_pos hs).le (by decide)
  rw [algorithm, cutoff hs hp, Nat.cast_pow, min_eq_left h, ← pow_add, period]

theorem gap_order (hs : 2 ≤ s) :
    0 < 1/(s:ℝ)^16 ∧ 1/(s:ℝ)^16 ≤ uniformGap s ∧ uniformGap s ≤ period s := by
  have h := (scale_pos hs).le
  unfold uniformGap period
  exact ⟨by positivity,
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h (by decide)),
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h (by decide))⟩

theorem period_time (hs : 2 ≤ s) : (↑(s^12 : ℕ):ℝ) * period s = 1 := by
  rw [period,Nat.cast_pow,mul_one_div,div_self (by positivity)]

theorem uniform_time (hs : 2 ≤ s) : (↑(s^15 : ℕ):ℝ) * uniformGap s = 1 := by
  rw [uniformGap,Nat.cast_pow,mul_one_div,div_self (by positivity)]

theorem short_span (hs : 2 ≤ s) : (count s:ℝ) * smallGap s = span s := by
  have h := count_pos hs
  rw [smallGap,mul_div_cancel₀ _ (by positivity : (count s:ℝ) ≠ 0)]

theorem small_pos (hs : 2 ≤ s) : 0 < smallGap s := by
  have h := count_pos hs
  unfold smallGap span
  positivity

theorem main_gap (hs : 2 ≤ s) : 1/(s:ℝ)^16 ≤ period s - count s * smallGap s := by
  rw [short_span hs,period,span]
  have h : (2:ℝ) ≤ s := by exact_mod_cast hs
  have h₁ : 1/(s:ℝ)^30 ≤ 1/(s:ℝ)^16 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  have h₂ : 2/(s:ℝ)^16 ≤ 1/(s:ℝ)^12 := by
    field_simp
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 4]
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith

theorem schedules (hs : 2 ≤ s) :
    (uniform s).length = s^15 ∧ (blocks s).length = s^15 ∧
    (uniform s).sum = 1 ∧ (blocks s).sum = 1 := by
  refine ⟨List.length_replicate,?_,?_,?_⟩
  · rw [blocks,repeatBlock_length,cluster_length,count_add_one hs,← pow_add]
  · rw [uniform,List.sum_replicate,nsmul_eq_mul, uniform_time hs]
  · rw [blocks,repeatBlock_sum,cluster_sum,period_time hs]

end CoulombDynamics.Returns.Example
