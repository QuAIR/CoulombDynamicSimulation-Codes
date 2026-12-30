module

public import CoulombDynamics.Uniform.Pi
public import CoulombDynamics.Uniform.Words

/-!
# Finite words for the inverse side length, including a very large box
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

variable {b : ℕ} {x : ℝ}

def gridRat (b : ℕ) (z : ℤ) : ℚ := (z : ℚ) / 2^b

@[simp] theorem gridRat_cast (b : ℕ) (z : ℤ) :
    (gridRat b z : ℝ) = gridValue b z := by simp [gridRat,gridValue]

def downRat (b : ℕ) (z : ℤ) : ℚ := gridRat b (max 0 (z-1))

theorem downRat_cast (s : DyadicSample b x) :
    (downRat b s.code : ℝ) = s.down := by rw [downRat,gridRat_cast,s.down_code]

def clip (b : ℕ) (z : ℤ) : ℤ := min z (2^(2*b))

theorem clip_eq (b : ℕ) (z : ℤ) :
    gridValue b (clip b z) = min (gridValue b z) (2^b) := by
  rw [clip,gridValue,Int.cast_min,← min_div_div_right (by positivity : (0:ℝ) ≤ 2^b)]
  push_cast
  rw [two_mul, pow_add,mul_div_cancel_right₀ _ (by positivity)]
  rfl

def clipped (s : DyadicSample b x) : DyadicSample b (min x (2^b)) where
  code := clip b s.code
  close := by
    rw [clip_eq]
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le s.close (by simpa using (unitError_pos b).le))

theorem inv_error (hx : 1 ≤ x) (s : DyadicSample b x) :
    |x⁻¹ - (max 1 (gridValue b s.code))⁻¹| ≤ unitError b := by
  have hy : 1 ≤ max 1 (gridValue b s.code) := le_max_left _ _
  rw [inv_sub_inv (by linarith) (by linarith),abs_div,abs_sub_comm]
  apply (div_le_self (abs_nonneg _) ((one_le_mul_of_one_le_of_one_le hx hy).trans
    (le_abs_self _))).trans
  rw [abs_le]
  obtain ⟨h,h'⟩ := abs_le.mp s.close
  constructor <;> cases le_total 1 (gridValue b s.code) with
  | inl he => rw [max_eq_right he]; linarith
  | inr he => rw [max_eq_left he]; linarith

theorem clip_error (hx : 1 ≤ x) (b : ℕ) :
    |x⁻¹ - (min x ((2:ℝ)^b))⁻¹| ≤ unitError b := by
  rcases le_total x ((2:ℝ)^b) with h|h
  · rw [min_eq_left h,sub_self,abs_zero]
    exact (unitError_pos _).le
  have h₁ := (inv_le_inv₀ (by linarith : 0 < x) (by positivity)).mpr h
  rw [min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h₁),unitError,one_div]
  linarith [inv_nonneg.mpr (by linarith : 0 ≤ x)]

def inverseSample (hx : 1 ≤ x) (s : DyadicSample (b+3) (min x ((2:ℝ)^(b+3)))) :
    DyadicSample b x⁻¹ where
  code := nearest b (max 1 (gridRat (b+3) s.code))⁻¹
  close := by
    apply nearest_close
    rw [Rat.cast_inv,Rat.cast_max,Rat.cast_one,gridRat_cast]
    have h₁ : 1 ≤ min x ((2:ℝ)^(b+3)) := le_min hx (one_le_pow₀ (by norm_num))
    refine (abs_sub_le _ (min x ((2:ℝ)^(b+3)))⁻¹ _).trans
      ((add_le_add (clip_error hx _) (inv_error h₁ s)).trans ?_)
    rw [unitError,unitError,pow_add]
    field_simp
    norm_num

end CoulombDynamics.Uniform
