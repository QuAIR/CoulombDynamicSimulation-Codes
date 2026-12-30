module

public import CoulombDynamics.Uniform.Arctangent

/-!
# Dyadic samples of π and its reciprocal from integer data
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

def nearest (b : ℕ) (x : ℚ) : ℤ := ⌊x * 2^b + 1/2⌋

theorem nearest_error (b : ℕ) (x : ℚ) :
    |(x:ℝ) - gridValue b (nearest b x)| ≤ unitError b / 2 := by
  have hp : (0:ℝ) < 2^b := by positivity
  have ha : (nearest b x : ℝ) ≤ (x:ℝ) * 2^b + 1/2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (show (nearest b x : ℚ) ≤ x * 2^b + 1/2 from Int.floor_le _)
    push_cast at h
    exact h
  have hb : (x:ℝ) * 2^b + 1/2 < (nearest b x : ℝ) + 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (show x * 2^b + 1/2 < (nearest b x : ℚ) + 1 from Int.lt_floor_add_one _)
    push_cast at h
    exact h
  rw [gridValue,unitError,abs_le]
  constructor <;> field_simp <;> linarith

theorem nearest_close {b : ℕ} {t : ℝ} {x : ℚ} (hx : |t - (x:ℝ)| ≤ unitError b / 2) :
    |t - gridValue b (nearest b x)| ≤ unitError b :=
  (abs_sub_le t (x:ℝ) _).trans ((add_le_add hx (nearest_error b x)).trans_eq (by ring))

theorem reciprocal_error (b : ℕ) :
    |1/Real.pi - ((1 / partialPi b : ℚ) : ℝ)| ≤ unitError b / 2 := by
  have h := pi_error b
  have hu : unitError b ≤ 1 := by
    rw [unitError,div_le_iff₀ (by positivity : (0:ℝ)<2^b),one_mul]
    exact one_le_pow₀ (by norm_num)
  have ha : 1 ≤ (partialPi b : ℝ) := by linarith [(abs_le.mp h).2,Real.pi_gt_three]
  have hb : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hb' : (partialPi b : ℝ) ≠ 0 := by linarith
  rw [Rat.cast_div,Rat.cast_one,div_sub_div _ _ Real.pi_pos.ne' hb',one_mul,mul_one,
    abs_div,abs_sub_comm,abs_of_pos (mul_pos Real.pi_pos (lt_of_lt_of_le one_pos ha))]
  exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hb ha)).trans h

def piSample (b : ℕ) : DyadicSample b Real.pi :=
  ⟨nearest b (partialPi b), nearest_close (pi_error b)⟩

def invPiSample (b : ℕ) : DyadicSample b (1/Real.pi) :=
  ⟨nearest b (1 / partialPi b), nearest_close (reciprocal_error b)⟩

theorem invPi_down (b : ℕ) :
    0 ≤ (invPiSample b).down ∧ (invPiSample b).down ≤ 1 / Real.pi ∧
      1 / Real.pi - (invPiSample b).down ≤ 2 * unitError b :=
  ⟨DyadicSample.nonneg _, DyadicSample.le _ (by positivity), DyadicSample.error _⟩

end CoulombDynamics.Uniform
