module

public import CoulombDynamics.Uniform.Rotation.Axis

/-!
# Integer division gives the prescribed dyadic rotation precision
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open scoped Matrix.Norms.L2Operator

def toFixed (f : Formula) (b : ℕ) : ℤ := f.eval.num*2^b / f.eval.den

theorem toFixed_eq (f : Formula) (b : ℕ) :
    toFixed f b = floorCode b f.eval.value := by
  rw [floorCode,Fraction.value,div_mul_eq_mul_div,Int.floor_div_natCast]
  have he : (f.eval.num:ℝ)*2^b = ((f.eval.num*2^b:ℤ):ℝ) := by push_cast; rfl
  rw [he,Int.floor_intCast]
  rfl

theorem numerator_size (f : Formula) (b : ℕ) :
    (f.eval.num*2^b).natAbs ≤ 2^(f.cost+b) := by
  rw [Int.natAbs_mul,Int.natAbs_pow,pow_add]
  exact Nat.mul_le_mul f.fits.2.1 le_rfl

def bits (b : ℕ) := 2*b+2

theorem squared (b : ℕ) : (1:ℝ)/2^bits b = (1/2^(b+1))^2 := by
  rw [bits,show 2*b+2=(b+1)*2 by omega,pow_mul,div_pow,one_pow]

theorem rounded_range (p : Probability) (b : ℕ) :
    0 ≤ gridValue b (floorCode b p.val) ∧ gridValue b (floorCode b p.val) ≤ 1 := by
  refine ⟨?_,(sub_nonneg.mp (floorCode_error b p.val).1).trans p.property.2⟩
  unfold gridValue floorCode
  have hp := p.property.1
  have hf : (0:ℤ) ≤ ⌊p.val*(2:ℝ)^b⌋ := Int.floor_nonneg.mpr (by positivity)
  exact div_nonneg (by exact_mod_cast hf) (by positivity)

def rounded (p : Probability) (b : ℕ) : Probability :=
  ⟨_,rounded_range p (bits b)⟩

theorem rounded_value {p : Probability} {f : Formula} (hf : f.eval.value = p.val) (b : ℕ) :
    (rounded p b).val = gridValue (bits b) (toFixed f (bits b)) := by
  rw [toFixed_eq,hf]
  rfl

theorem rounded_close (p : Probability) (b : ℕ) : |p.val-(rounded p b).val| ≤ (1/2^(b+1))^2 := by
  rw [← squared]
  have h := floorCode_error (bits b) p.val
  change |p.val-gridValue (bits b) (floorCode (bits b) p.val)| ≤ _
  rw [abs_of_nonneg h.1]
  exact h.2.le

theorem rounded_error (p : Probability) (b : ℕ) :
    ‖(rounded p b).pulse.matrix - p.pulse.matrix‖ ≤ 1 / (2:ℝ)^b := by
  rw [norm_sub_rev]
  refine (pulse_error p _ (by positivity) (rounded_close p b)).trans_eq ?_
  rw [pow_succ]
  field_simp

end CoulombDynamics.Uniform.Rotation
