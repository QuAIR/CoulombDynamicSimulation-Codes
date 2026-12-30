module

public import CoulombDynamics.Uniform.Height
public import CoulombDynamics.Frame.Budget

/-!
# Bit lengths of integer readouts and clamped samples
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

variable {b w L : ℕ} {x : ℝ}

theorem grid_magnitude {z : ℤ} (h : |gridValue b z| ≤ (2:ℝ)^w) :
    z.natAbs ≤ 2^(w+b) := by
  rw [gridValue,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^b),
    div_le_iff₀ (by positivity : 0 < (2:ℝ)^b), ← pow_add, ← Int.cast_abs,← Nat.cast_natAbs] at h
  exact_mod_cast h

theorem Height.grid {z : ℤ} (h : |gridValue b z| ≤ (2:ℝ)^w) :
    Height (w+b) (gridValue b z) :=
  ⟨z, 2^b, by positivity, grid_magnitude h,
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _), by simp [gridValue]⟩

theorem Height.grid_nonneg {z : ℤ} (h : 0 ≤ gridValue b z) (hu : gridValue b z ≤ (2:ℝ)^w) :
    Height (w+b) (gridValue b z) :=
  grid ((abs_of_nonneg h).le.trans hu)

theorem sample_magnitude (s : DyadicSample b x) (h : |x| ≤ (2 : ℝ)^w) :
    |gridValue b s.code| ≤ (2:ℝ)^(w+1) := by
  have he := s.close
  rw [abs_sub_comm] at he
  have hh : unitError b ≤ 1 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hh' := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=w)
  rw [pow_succ]
  linarith [abs_sub_abs_le_abs_sub (gridValue b s.code) x]

theorem sample_code_bound (s : DyadicSample b x) (h : |x| ≤ (2:ℝ)^w) :
    s.code.natAbs ≤ 2^(w+1+b) :=
  grid_magnitude (sample_magnitude s h)

theorem sample_height (s : DyadicSample b x) (h : |x| ≤ (2:ℝ)^w) :
    Height (w+1+b) (gridValue b s.code) :=
  .grid (sample_magnitude s h)

theorem down_height (s : DyadicSample b x) (hx : 0 ≤ x) (hu : x ≤ (2:ℝ)^w) :
    Height (w+b) s.down := by
  have hn := s.nonneg
  have he := (s.le hx).trans hu
  rw [s.down_code] at hn he ⊢
  exact .grid_nonneg hn he

theorem pi_code_bound (b : ℕ) : (piSample b).code.natAbs ≤ 2^(2+1+b) :=
  sample_code_bound _ (by rw [abs_of_pos Real.pi_pos]; norm_num; exact Real.pi_lt_four.le)

theorem reciprocal_code_bound (b : ℕ) : (invPiSample b).code.natAbs ≤ 2^(0+1+b) :=
  sample_code_bound _ (by
    rw [abs_of_pos (by positivity : (0:ℝ) < 1 / Real.pi),pow_zero]
    exact div_le_self (by norm_num) (by linarith [Real.pi_gt_three]))

end CoulombDynamics.Uniform
