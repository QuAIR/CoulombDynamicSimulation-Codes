module

public import CoulombDynamics.Uniform.Rotation.Dyadic
public import CoulombDynamics.Workspace.Diagonal

/-!
# Lipschitz bounds for phase twists, inverse pulses and square roots
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open scoped Matrix.Norms.L2Operator
open Workspace

theorem twist_axis (a b : Axis) (s : ℝ) :
    ‖a.twist (cis s) - b.twist (cis s)‖ ≤ ‖a.op - b.op‖ := by
  rw [Axis.twist,Axis.twist,add_sub_add_left_eq_sub,← smul_sub,norm_smul,norm_div]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Complex.norm_ofNat, div_le_one (by norm_num : (0:ℝ) < 2)]
  have h := norm_sub_le (1:ℂ) (cis s)
  rw [norm_one,norm_cis] at h
  exact h.trans (by norm_num)

theorem twist_angle (a : Axis) (s t : ℝ) :
    ‖a.twist (cis s) - a.twist (cis t)‖ ≤ |s-t| := by
  rw [Axis.twist,Axis.twist,add_sub_add_comm,← sub_smul,← sub_smul,← sub_div,← sub_div,
    add_sub_add_left_eq_sub,sub_sub_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,unit_norm,norm_one,mul_one,mul_one,norm_div,norm_div,
      Complex.norm_ofNat,norm_sub_rev (cis t) (cis s),add_halves]
  exact cis_sub_le _ _

def discrepancy (a b : Pulse) := ‖a.axis.op-b.axis.op‖ + |a.angle-b.angle|

theorem matrix_error (a b : Pulse) : ‖a.matrix-b.matrix‖ ≤ discrepancy a b := by
  exact (norm_sub_le_norm_sub_add_norm_sub a.matrix (b.axis.twist (cis a.angle))
    b.matrix).trans (add_le_add (twist_axis _ _ _) (twist_angle _ _ _))

@[simp] theorem error_inverse (a b : Pulse) :
    discrepancy a.inverse b.inverse = discrepancy a b := by
  simp only [discrepancy,Pulse.inverse,neg_sub_neg,abs_sub_comm b.angle a.angle]

theorem error_half (a b : Pulse) : discrepancy a.half b.half ≤ discrepancy a b := by
  simp only [discrepancy,Pulse.half,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_nonneg (a.angle-b.angle)]

end CoulombDynamics.Uniform.Rotation
