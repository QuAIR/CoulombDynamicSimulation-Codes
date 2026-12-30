module

public import CoulombDynamics.Uniform.Rotation.Tape
public import CoulombDynamics.Uniform.ArcBits

/-!
# Evaluating rational radians and rational multiples of π
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open CoulombDynamics.Frame

def rat (f : Formula) : ℚ := f.eval.num / (f.eval.den:ℚ)

theorem rat_value (f : Formula) : (rat f:ℝ) = f.eval.value := by
  simp [rat,Fraction.value]

def turnRat (b : ℕ) (x : Formula) : ℚ :=
  rat x * (1 / partialPi (b+4+x.cost)) / 2

theorem turnRat_bound (b : ℕ) (x : Formula) :
    Height (x.cost+piWidth (b+4+x.cost)+1) (turnRat b x:ℝ) := by
  rw [turnRat,Rat.cast_div,Rat.cast_mul,rat_value,Rat.cast_ofNat]
  exact (x.height.mul (invPi_height _)).div
    (by simpa using Height.of_nat (w:=1) 2 (by decide))

theorem turnRat_close (b : ℕ) (x : Formula) :
    |x.eval.value/(2*Real.pi) - (turnRat b x:ℝ)| ≤ unitError (b+4)/2 := by
  rw [turnRat,Rat.cast_div,Rat.cast_mul,rat_value,Rat.cast_ofNat]
  have he : ∀ t s : ℝ, t/(2*Real.pi) - t*s/2 = t * (1/Real.pi-s) / 2 := by
    intros
    field_simp
  rw [he,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  gcongr
  refine (mul_le_mul x.height.bound (reciprocal_error _) (abs_nonneg _) (by positivity)).trans ?_
  rw [unitError,unitError,pow_add _ (b+4)]
  field_simp
  norm_num

def radian (b : ℕ) (x : Formula) : Reading b x.eval.value :=
  ⟨nearest (b+4) (turnRat b x),nearest_close (turnRat_close b x)⟩

def multiple (b : ℕ) (x : Formula) : Reading b (x.eval.value * Real.pi) where
  code := nearest (b+4) (rat x/2)
  close := by
    apply nearest_close
    rw [Rat.cast_div,rat_value,Rat.cast_ofNat,mul_div_mul_right _ _ Real.pi_pos.ne',sub_self,abs_zero]
    exact div_nonneg (unitError_pos _).le (by norm_num)

theorem reduce_code (b : ℕ) (x : Formula) {a : Axis} (h : x.eval.value = a.probability) :
    ((index (coinOf a) (bits b)).val:ℤ) = toFixed x (bits b) := by
  rw [index_val,toFixed_eq,h]
  rfl

end CoulombDynamics.Uniform.Rotation
