module

public import CoulombDynamics.Leaf.Collision
public import CoulombDynamics.Leaf.Attenuation

/-!
# Integer widths and cancellation of internal band factors

The exact band endpoints use powers of two. For address generation the
square root is rounded upwards to a power of two, and the smaller exact
window is restored by an endpoint test. Every interior band pays one
extra factor of at most two.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

def rise (j : ℕ) := (2:ℝ)^((j+1)/2)

def contact (m : ℕ) := 4 * bareScale m

def rate (m J : ℕ) (D : ℝ) := 16 * J * contact m / D

def openCost (m J : ℕ) (D : ℝ) (k : ℕ) := (rate m J D)^k * (2 * contact m * D)

theorem rise_ge (j : ℕ) : 1 ≤ rise j := one_le_pow₀ (by norm_num)

theorem rise_pos (j : ℕ) : 0 < rise j := zero_lt_one.trans_le (rise_ge j)

theorem rise_zero : rise 0 = 1 := by norm_num [rise]

theorem rise_lower (j : ℕ) : bandScale j ≤ rise j := by
  rw [bandScale, Real.sqrt_le_iff]
  refine ⟨(rise_pos _).le, ?_⟩
  rw [rise, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem rise_sq (j : ℕ) : rise j^2 ≤ 2*2^j := by
  rw [rise, ← pow_mul, ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem rise_le (j : ℕ) : rise j ≤ 2^j := by
  unfold rise
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem contact_pos (m : ℕ) : 0 < contact m := mul_pos (by norm_num) (bareScale_pos _)

variable {m J : ℕ} {D : ℝ}

theorem rate_pos (hJ : 1 ≤ J) (hD : 1 ≤ D) (m : ℕ) : 0 < rate m J D := by
  have hp := contact_pos m
  unfold rate
  positivity

theorem openCost_pos (hJ : 1 ≤ J) (hD : 1 ≤ D) (m k : ℕ) : 0 < openCost m J D k := by
  have hp := contact_pos m
  have hr := rate_pos hJ hD m
  unfold openCost
  positivity

theorem band_radius_pos (hD : 1 ≤ D) (j : ℕ) : 0 < radius D (bandScale j) := by
  rw [bandScale, dyadic_radius]
  positivity

theorem rise_first (D : ℝ) (v : ℕ) :
    2 * radius D (bandScale v) ≤ (2*D*rise v)^2 := by
  have hs := radius_mono (show 0 ≤ bandScale v from zero_le_one.trans (bandScale_ge _))
    (rise_lower v) (D := D)
  unfold radius at hs ⊢
  nlinarith [show 0 ≤ D^2 * rise v^2 by positivity]

theorem rise_window (hD : 1 ≤ D) (u v : ℕ) :
    (window D (bandScale u) (bandScale v))^2 ≤ (window D (rise u) (rise v))^2 := by
  have hu := bandScale_ge u
  have hv := bandScale_ge v
  have hu' := rise_pos u
  have hv' := rise_pos v
  unfold window
  gcongr <;> exact rise_lower _

def stepCost (m J : ℕ) (D : ℝ) (k v : ℕ) :=
  8 * openCost m J D k * contact m * rise v / D

theorem stepCost_pos (hJ : 1 ≤ J) (hD : 1 ≤ D) (m k v : ℕ) : 0 < stepCost m J D k v := by
  have hp := contact_pos m
  have hr := openCost_pos hJ hD m k
  have hv := rise_pos v
  unfold stepCost
  positivity

theorem stepCost_le (hJ : 1 ≤ J) (hD : 1 ≤ D) (m k u v : ℕ) :
    2 * (openCost m J D k * rise u / radius D (bandScale u)) *
      (contact m * window D (rise u) (rise v)) ≤ stepCost m J D k v := by
  have hd := zero_lt_one.trans_le hD
  have hp := contact_pos m
  have hr := openCost_pos hJ hD m k
  have hv := rise_pos v
  rw [bandScale, dyadic_radius, window, stepCost]
  field_simp
  nlinarith [rise_sq u]

theorem stepCost_sum (D : ℝ) (m J k v : ℕ) :
    2 * (J * stepCost m J D k v) = openCost m J D (k+1) * rise v := by
  unfold stepCost openCost rate
  rw [pow_succ]
  ring

theorem endCost_le (hJ : 1 ≤ J) (hD : 1 ≤ D) (m k u : ℕ) :
    openCost m J D k * rise u / radius D (bandScale u) ≤ openCost m J D k / D^2 := by
  have hp := openCost_pos hJ hD m k
  rw [bandScale, dyadic_radius]
  field_simp
  exact rise_le _

theorem inverseCost_le (hJ : 1 ≤ J) (hD : 1 ≤ D) (m k : ℕ) :
    2 * (J * (openCost m J D k / D^2)) ≤ (rate m J D)^(k+1) := by
  have hr := rate_pos hJ hD m
  calc
    _ = rate m J D ^ (k+1) / 4 := by
      unfold openCost
      rw [pow_succ (rate m J D)]
      generalize rate m J D ^ k = z
      unfold rate
      have hd := zero_lt_one.trans_le hD
      field_simp
      ring
    _ ≤ _ := div_le_self (by positivity) (by norm_num)

theorem retainedCost_le (hJ : 1 ≤ J) (hD : 1 ≤ D) (m k : ℕ) :
    openCost m J D k * rise 0 ≤ D^2 * (rate m J D)^(k+1) := by
  have hr := rate_pos hJ hD m
  have hp := contact_pos m
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  rw [rise_zero, mul_one, openCost, pow_succ (rate m J D), mul_left_comm (D^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold rate
  field_simp
  linarith

end CoulombDynamics.Leaf
