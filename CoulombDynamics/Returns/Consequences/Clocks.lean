module

public import CoulombDynamics.Returns.Clocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The spacing for a prescribed signal

The parameter `x` is the required squared signal in units of the particle
count. At `x = 1` this recovers the detection scale. At `x = n^(1/3)`
it gives the stronger signal available at the algorithmic spacing.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Model

variable {n K : ℕ} {Λ x h z T : ℝ}

def spacing (n : ℕ) (Λ x : ℝ) : ℝ :=
  max (Real.sqrt x * (n:ℝ)^(-7/6:ℝ) / Λ) (x * (n:ℝ)^(-8/3:ℝ))

@[simp] theorem spacing_one (n : ℕ) (Λ : ℝ) :
    spacing n Λ 1 = detection n Λ := by
  simp [spacing,detection]

theorem spacing_iff (hn : 1 ≤ n) (hΛ : 0 < Λ) (hh : 0 ≤ h)
    (hx : 0 ≤ x) (hx' : x ≤ n) :
    spacing n Λ x ≤ h ↔ Real.sqrt x * Real.sqrt n ≤ signal n Λ h := by
  have hnp : 0 < (n : ℝ) := by positivity
  have h₀ : Real.sqrt x * Real.sqrt n ≤ n :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx') (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hnp.le)
  have h₁ : Real.sqrt x * Real.sqrt n ≤ (n:ℝ)^(5/3:ℝ) * h * Λ ↔
      Real.sqrt x * (n:ℝ)^(-7/6:ℝ) / Λ ≤ h := by
    rw [div_le_iff₀ hΛ, mul_assoc ((n:ℝ)^(5/3:ℝ)), ← div_le_iff₀' (by positivity :
      0 < (n:ℝ)^(5/3:ℝ)), mul_div_assoc, Real.sqrt_eq_rpow (n:ℝ), ← Real.rpow_sub hnp]
    norm_num
  have h₂ : Real.sqrt x * Real.sqrt n ≤ (n:ℝ)^(11/6:ℝ) * Real.sqrt h ↔
      x * (n:ℝ)^(-8/3:ℝ) ≤ h := by
    rw [← div_le_iff₀' (by positivity : 0 < (n:ℝ)^(11/6:ℝ)), mul_div_assoc,
      Real.le_sqrt (by positivity) hh, mul_pow, Real.sq_sqrt hx, Real.sqrt_eq_rpow,
      ← Real.rpow_sub hnp, ← Real.rpow_mul_natCast hnp.le]
    norm_num
  simp only [spacing,signal,max_le_iff,le_min_iff,h₀,true_and,h₁,h₂]

theorem spacing_sq_iff (hn : 1 ≤ n) (hΛ : 0 < Λ) (hh : 0 ≤ h)
    (hx : 0 ≤ x) (hx' : x ≤ n) :
    spacing n Λ x ≤ h ↔ x * n ≤ (signal n Λ h)^2 := by
  rw [spacing_iff hn hΛ hh hx hx', ← Real.sqrt_mul hx]
  apply Real.sqrt_le_left
  unfold signal
  positivity

theorem spacing_pos (hn : 1 ≤ n) (Λ : ℝ) (hx : 0 < x) : 0 < spacing n Λ x :=
  lt_of_lt_of_le (by positivity : 0 < x * (n:ℝ)^(-8/3:ℝ)) (le_max_right _ _)

theorem spacing_compare (hn : 1 ≤ n) (hΛ : 0 < Λ) (hz : 0 ≤ z)
    (ha : Real.sqrt x * (n:ℝ)^(-7/6:ℝ) ≤ z * (n:ℝ)^(-1:ℝ))
    (hb : x * (n:ℝ)^(-8/3:ℝ) ≤ z * (n:ℝ)^(-(2:ℝ))) :
    spacing n Λ x ≤ z * algorithm n Λ := by
  have hnp : 0 < (n : ℝ) := by positivity
  have hm := lt_min hnp hΛ
  rw [spacing,algorithm,max_le_iff]
  constructor
  · calc
      _ ≤ z * (n:ℝ)^(-1:ℝ) / Λ := div_le_div_of_nonneg_right ha hΛ.le
      _ = z * (1/((n:ℝ)*Λ)) := by rw [Real.rpow_neg_one]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hnp.le)) hz
  calc
    _ ≤ z * (n:ℝ)^(-(2:ℝ)) := hb
    _ = z * (1/((n:ℝ)*n)) := by rw [Real.rpow_neg hnp.le,Real.rpow_two,pow_two,one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hnp.le)) hz

/-- The explicit separation of the clocks in the matching regime. -/
theorem detection_ratio (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    detection n Λ / algorithm n Λ ≤ (n:ℝ)^(-1/6:ℝ) := by
  have hnp : 0 < (n:ℝ) := by positivity
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ (algorithm_pos hn hΛ), ← spacing_one]
  refine spacing_compare hn hΛ (by positivity) ?_ ?_
  · rw [Real.sqrt_one,one_mul,← Real.rpow_add hnp]
    norm_num
  rw [one_mul,← Real.rpow_add hnp]
  exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)

theorem signal_algorithm (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    (n:ℝ)^(2/3:ℝ) ≤ signal n Λ (algorithm n Λ) := by
  have hnp : 0 < (n:ℝ) := by positivity
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : (n:ℝ)^(1/3:ℝ) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (show (1/3:ℝ) ≤ 1 by norm_num)
  have hroot : Real.sqrt ((n:ℝ)^(1/3:ℝ)) = (n:ℝ)^(1/6:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hnp.le]
    norm_num
  have hid : Real.sqrt ((n:ℝ)^(1/3:ℝ)) * Real.sqrt n = (n:ℝ)^(2/3:ℝ) := by
    rw [hroot,Real.sqrt_eq_rpow,← Real.rpow_add hnp]
    norm_num
  rw [← hid,← spacing_iff hn hΛ (algorithm_pos hn hΛ).le (by positivity) hx]
  refine (spacing_compare hn hΛ (show (0:ℝ) ≤ 1 by norm_num) ?_ ?_).trans_eq (one_mul _)
  · rw [hroot,← Real.rpow_add hnp,one_mul]
    norm_num
  rw [← Real.rpow_add hnp,one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)

/-- Substituting the endpoint spacing in the total gate count. -/
theorem algorithm_work (hn : 1 ≤ n) (hΛ : 0 < Λ) (ht : T = K * algorithm n Λ) :
    T * (n:ℝ)^2 * min (n:ℝ) Λ = (n:ℝ)*K := by
  have hnp : 0 < (n:ℝ) := by positivity
  have hm := lt_min hnp hΛ
  rw [ht,algorithm]
  field_simp

end CoulombDynamics.Returns
