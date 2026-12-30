module

public import CoulombDynamics.Returns.Distinguish
public import CoulombDynamics.Model.Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# From a coherence signal to a gate floor

The constants are separated from both system size and step length. The
proof keeps the dependence on the signal even below the fixed-error scale.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Matrix Fermion Execution
open scoped Matrix.Norms.L2Operator

def tolerance (a C : ℝ) : ℝ := a^2 / (80 + 16*C^2)

theorem tolerance_pos {a : ℝ} (ha : 0 < a) (C : ℝ) : 0 < tolerance a C := by
  unfold tolerance
  positivity

theorem tolerance_le {a C ε : ℝ} (he : 0 ≤ ε) (h : ε ≤ tolerance a C) :
    80 * ε ≤ a^2 ∧ 16 * ε * C^2 ≤ a^2 := by
  have hm := (le_div_iff₀ (by positivity : 0 < 80 + 16*C^2)).mp h
  constructor <;> nlinarith [mul_nonneg he (sq_nonneg C)]

theorem spread_bound {k n S C : ℝ} (hk : 0 ≤ k) (hn : 0 < n) (hkn : k ≤ n) :
    (k/n)^2 * (Real.sqrt n + C*S)^2 + k + ((k/n)^2 * n + k) ≤
      5*k + 2*C^2 * ((k/n)^2 * S^2) := by
  have hb : (Real.sqrt n + C*S)^2 ≤ 2*n + 2*C^2*S^2 := by
    nlinarith [sq_nonneg (Real.sqrt n - C*S), Real.sq_sqrt hn.le]
  have hsq : (k/n)^2 * n ≤ k := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hkn hk]
  calc
    _ ≤ (k/n)^2 * (2*n + 2*C^2*S^2) + k + ((k/n)^2 * n + k) := by gcongr
    _ = 3 * ((k/n)^2 * n) + 2*k + 2*C^2 * ((k/n)^2 * S^2) := by ring
    _ ≤ _ := by linarith

theorem signal_bound {k n S a C ε : ℝ} (hk : 0 ≤ k) (hn : 0 < n) (ha : 0 < a)
    (he : 0 ≤ ε) (ht : ε ≤ tolerance a C)
    (h : (k/n * (a*S))^2 ≤ 4 * ε * (5*k + 2*C^2 * ((k/n)^2 * S^2))) :
    k * S^2 ≤ 40 / a^2 * ε * n^2 := by
  by_cases hz : k = 0
  · rw [hz, zero_mul]
    positivity
  have hpos : 0 < k := hk.lt_of_ne (Ne.symm hz)
  have hm := mul_le_mul_of_nonneg_right (tolerance_le he ht).2
    (show 0 ≤ (k/n)^2 * S^2 by positivity)
  have h' : a^2 * ((k/n)^2 * S^2) ≤ 40 * ε * k := by
    linarith only [h,hm]
  have h'' := mul_le_mul_of_nonneg_right h' (sq_nonneg n)
  rw [show a^2 * ((k/n)^2 * S^2) * n^2 = k * a^2 * (k * S^2) by field_simp] at h''
  apply le_of_mul_le_mul_left _ (show 0 < k * a^2 by positivity)
  exact h''.trans (le_of_eq (by field_simp))

theorem half_threshold {k n S a ε : ℝ} (hn : 0 < n)
    (hb : k*S^2 ≤ 40 / a^2 * ε * n^2)
    (hS : 80 / a^2 * ε * n ≤ S^2) (hS' : 0 < S) : k ≤ n/2 := by
  have h : k*S^2 ≤ n/2 * S^2 := hb.trans <| calc
    _ = n/2 * (80/a^2 * ε * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)
  exact le_of_mul_le_mul_right h (by positivity)

theorem fixed_threshold {n S a C ε : ℝ} (hn : 0 < n) (ha : 0 < a)
    (he : 0 ≤ ε) (ht : ε ≤ tolerance a C) (hS : Real.sqrt n ≤ S) :
    80 / a^2 * ε * n ≤ S^2 := by
  have h : 80 / a^2 * ε ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
    exact (tolerance_le he ht).1
  exact (mul_le_of_le_one_left hn.le h).trans <|
    (Real.sq_sqrt hn.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hS 2)

end CoulombDynamics.Returns
