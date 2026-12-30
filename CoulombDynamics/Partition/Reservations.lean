module

public import CoulombDynamics.Partition.Capacity
public import Mathlib.Algebra.Order.Floor.Div
public import CoulombDynamics.Partition.Interpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Static reservations in the recursive tree

Exact natural-number widths include unused slots. The lower bound on the
smallest reservation and the shrinkage of the largest item are simultaneous.
-/

@[expose] public section

namespace CoulombDynamics.Partition

open Real

/-- Internal amplitude and overflow slack. -/
noncomputable def amplitude (Q : ℕ) : ℝ := (Q : ℝ) / (Q + 1)
noncomputable def slack (Q : ℕ) : ℝ := 1 / (Q : ℝ)

/-- First and last calls have the same fixed capacity. -/
def forwardWidth (Q S : ℕ) : ℕ := min S (((Q + 3) * S) ⌈/⌉ (2 * Q))

/-- Reservation for the inverse call. -/
def inverseWidth (Q S : ℕ) : ℕ := min S ((2 * S) ⌈/⌉ Q)

theorem amplitude_bounds {Q : ℕ} (hq : 0 < Q) :
    1 / 2 ≤ amplitude Q ∧ amplitude Q < 1 := by
  have h1 : 1 ≤ (Q : ℝ) := by exact_mod_cast hq
  simp only [amplitude, le_div_iff₀ (by positivity : 0 < (Q : ℝ) + 1),
    div_lt_iff₀ (by positivity : 0 < (Q : ℝ) + 1)]
  constructor <;> linarith

theorem forward_fraction {Q : ℕ} (hq : 0 < Q) :
    forwardShare (amplitude Q) = ((Q : ℝ) + 1) / (2 * Q) := by
  unfold forwardShare amplitude
  field_simp

theorem inverse_fraction {Q : ℕ} (hq : 0 < Q) :
    inverseShare (amplitude Q) = slack Q := by
  rw [inverseShare_eq _ (amplitude_bounds hq).1, forward_fraction hq, slack]
  field_simp
  ring

/-- Equation `eq:fractions`. -/
theorem fraction_sum {Q : ℕ} (hq : 0 < Q) :
    2 * forwardShare (amplitude Q) + inverseShare (amplitude Q) = 1 + 2 / (Q : ℝ) := by
  rw [forward_fraction hq, inverse_fraction hq, slack]
  field_simp
  ring

theorem ceilDiv_real (m n : ℕ) (hn : 0 < n) : m ⌈/⌉ n = ⌈(m : ℝ) / n⌉₊ := by
  have h (k : ℕ) : m ⌈/⌉ n ≤ k ↔ ⌈(m : ℝ) / n⌉₊ ≤ k := by
    rw [ceilDiv_le_iff_le_mul hn, Nat.ceil_le, div_le_iff₀ (by positivity), mul_comm n k]
    norm_cast
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem forwardWidth_eq {Q : ℕ} (S : ℕ) (hq : 0 < Q) :
    forwardWidth Q S = capacity (forwardShare (amplitude Q)) (slack Q) S := by
  rw [forwardWidth, capacity, ceilDiv_real _ _ (by positivity), forward_fraction hq, slack]
  congr 2
  push_cast
  field_simp
  ring

theorem inverseWidth_eq {Q : ℕ} (S : ℕ) (hq : 0 < Q) :
    inverseWidth Q S = capacity (inverseShare (amplitude Q)) (slack Q) S := by
  rw [inverseWidth, capacity, ceilDiv_real _ _ hq, inverse_fraction hq, slack]
  congr 2
  push_cast
  field_simp
  ring

theorem capacity_le (p δ : ℝ) (S : ℕ) : capacity p δ S ≤ S := min_le_left _ _

theorem capacity_rounding {p δ : ℝ} (S : ℕ) (hp : 0 ≤ p) (hd : 0 ≤ δ) :
    (capacity p δ S : ℝ) ≤ (p + δ) * S + 1 :=
  (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.ceil_lt_add_one (by positivity)).le

theorem capacity_lower {p : ℝ} {Q : ℕ} (S : ℕ) (hq : 0 < Q) (hp : 0 ≤ p) :
    S ≤ Q * capacity p (slack Q) S := by
  have hq' : 0 < (Q : ℝ) := by exact_mod_cast hq
  rw [capacity]
  rcases le_total S ⌈(p + slack Q) * S⌉₊ with h | h
  · rw [min_eq_left h]
    exact Nat.le_mul_of_pos_left S hq
  · rw [min_eq_right h]
    have hc := Nat.le_ceil ((p + slack Q) * S)
    have hs : (S : ℝ) / Q ≤ (p + slack Q) * S := by
      rw [slack, add_mul, one_div, inv_mul_eq_div]
      exact le_add_of_nonneg_left (by positivity)
    have ht := (div_le_iff₀ hq').mp (hs.trans hc)
    rw [mul_comm]
    exact_mod_cast ht

theorem reserved_bounds {Q : ℕ} (S : ℕ) (hq : 0 < Q) :
    forwardWidth Q S ≤ S ∧ inverseWidth Q S ≤ S ∧
    S ≤ Q * forwardWidth Q S ∧ S ≤ Q * inverseWidth Q S := by
  have hp : 0 ≤ forwardShare (amplitude Q) := by rw [forward_fraction hq]; positivity
  have hi : 0 ≤ inverseShare (amplitude Q) := by rw [inverse_fraction hq, slack]; positivity
  rw [forwardWidth_eq S hq, inverseWidth_eq S hq]
  exact ⟨capacity_le _ _ _, capacity_le _ _ _, capacity_lower S hq hp, capacity_lower S hq hi⟩

/-- Two forward reservations, one inverse reservation, and all three roundings. -/
theorem reserved_sum {Q S : ℕ} (hq : 0 < Q) :
    2 * (forwardWidth Q S : ℝ) + inverseWidth Q S ≤ (1 + 5 / (Q : ℝ)) * S + 3 := by
  have hd : 0 ≤ slack Q := by unfold slack; positivity
  have hp : 0 ≤ forwardShare (amplitude Q) := by rw [forward_fraction hq]; positivity
  have hi : 0 ≤ inverseShare (amplitude Q) := by rw [inverse_fraction hq]; exact hd
  have hf := capacity_rounding S hp hd
  have hr := capacity_rounding S hi hd
  have he := fraction_sum hq
  rw [forwardWidth_eq S hq, inverseWidth_eq S hq]
  calc
    _ ≤ (2 * forwardShare (amplitude Q) + inverseShare (amplitude Q) + 3 * slack Q) * S + 3 :=
      by linarith
    _ = _ := by rw [he, slack]; ring

/-- Nonempty internal batches above the invariant threshold pay a factor
at most `1 + 6/Q`, including the rounding surcharges. -/
theorem reserved_sum_large {Q S : ℕ} (hq : 2 ≤ Q) (hs : Q ^ 3 ≤ S) :
    2 * (forwardWidth Q S : ℝ) + inverseWidth Q S ≤ (1 + 6 / (Q : ℝ)) * S := by
  have hq' : 2 ≤ (Q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (Q : ℝ) := by linarith
  have hs' : (Q : ℝ) ^ 3 ≤ S := by exact_mod_cast hs
  have h3 : 3 ≤ (S : ℝ) / Q := by
    rw [le_div_iff₀ hq0]
    nlinarith [mul_nonneg hq0.le (show 0 ≤ (Q : ℝ) ^ 2 - 3 by nlinarith)]
  refine (reserved_sum (S := S) (Q := Q) (by omega)).trans ?_
  calc
    _ ≤ (1 + 5 / (Q : ℝ)) * S + S / (Q : ℝ) := add_le_add_right h3 _
    _ = _ := by ring

/-- Initial ratio after three uncompressed levels. -/
theorem initial_width_invariant {Q N w : ℕ} (h : (32 * Q) ^ 3 * w ≤ 2 * N) :
    Q ^ 3 * w ≤ 2 * N := by
  refine le_trans ?_ h
  gcongr
  omega

/-- The ratio invariant is maintained at every later split even on the
smallest reservation. The widths can be zero on unused slots. -/
theorem width_invariant_step {Q S S' w w' : ℕ} (hq : 0 < Q) (hs : Q ^ 3 * w ≤ S)
    (hsmall : S ≤ Q * S') (hchild : 32 * Q * w' ≤ w) : Q ^ 3 * w' ≤ S' := by
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    Q * (Q ^ 3 * w') = Q ^ 3 * (Q * w') := by ring
    _ ≤ Q ^ 3 * w := Nat.mul_le_mul_left _ ((show Q * w' ≤ 32 * Q * w' by
      rw [mul_assoc]; omega).trans hchild)
    _ ≤ S := hs
    _ ≤ Q * S' := hsmall

/-- Numerical exponent in the local error recurrence. -/
theorem width_exponent {Q S : ℕ} {w η : ℝ} (hq : 0 < Q) (hw : 0 < w)
    (hs : (Q : ℝ) ^ 3 * w ≤ S) (he : η ≤ 1 / (2 * Q)) :
    exp (-((slack Q - η) ^ 2 * S / w)) ≤ exp (-(Q : ℝ) / 4) := by
  have hq' : 0 < (Q : ℝ) := by exact_mod_cast hq
  have hgap : 1 / (2 * (Q : ℝ)) ≤ slack Q - η := by
    rw [slack]
    have hid : 1 / (Q : ℝ) = 1 / (2 * Q) + 1 / (2 * Q) := by ring
    linarith
  rw [exp_le_exp, neg_div, neg_le_neg_iff]
  calc
    (Q : ℝ) / 4 = (1 / (2 * (Q : ℝ))) ^ 2 * (Q ^ 3 * w) / w := by field_simp; norm_num
    _ ≤ _ := by gcongr

end CoulombDynamics.Partition
