module

public import CoulombDynamics.Uniform.Coefficients.Budget
public import CoulombDynamics.Execution.Approximation

/-!
# Operator error of a rotation with two probability amplitudes
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open scoped Matrix.Norms.L2Operator

variable {x y e : ℝ}

theorem root_error (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) (h : |x-y| ≤ e^2) :
    |√x-√y| ≤ e := by
  have h₁ := Real.sq_sqrt hx
  have h₂ := Real.sq_sqrt hy
  rcases le_total (√x) (√y) with h'|h'
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    have hc := mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg x)
    nlinarith [le_trans (neg_le_abs (x-y)) h]
  rw [abs_of_nonneg (sub_nonneg.mpr h')]
  have hc := mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg y)
  nlinarith [le_trans (le_abs_self (x-y)) h]

def z : Probability := ⟨1,by norm_num⟩
def xAxis : Probability := ⟨0,by norm_num⟩

theorem unit_norm (a : Axis) : ‖a.op‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self a.op
  rw [a.star,a.square,norm_one] at h
  nlinarith [norm_nonneg a.op]

theorem decomposition (p : Probability) :
    p.axis.op = p.first • z.axis.op + p.second • xAxis.axis.op := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Probability.axis,z,xAxis,Probability.first,Probability.second]

theorem axis_error (p q : Probability) (he : 0 ≤ e) (h : |p.val-q.val| ≤ e^2) :
    ‖p.axis.op-q.axis.op‖ ≤ 2*e := by
  have h₁ : ‖p.first-q.first‖ ≤ e := by
    rw [Probability.first,Probability.first,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact root_error p.property.1 q.property.1 he h
  have h₂ : ‖p.second-q.second‖ ≤ e := by
    rw [Probability.second,Probability.second,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply root_error (sub_nonneg.mpr p.property.2) (sub_nonneg.mpr q.property.2) he
    rw [show 1-p.val-(1-q.val) = -(p.val-q.val) by ring,abs_neg]
    exact h
  rw [decomposition p,decomposition q,add_sub_add_comm,← sub_smul,← sub_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,unit_norm,unit_norm,mul_one,mul_one,two_mul]
  exact add_le_add h₁ h₂

theorem pulse_error (p q : Probability) (he : 0 ≤ e) (h : |p.val-q.val| ≤ e^2) :
    ‖p.pulse.matrix-q.pulse.matrix‖ ≤ 2*e := by
  rw [Probability.pulse,Probability.pulse,Pulse.reflection_matrix,Pulse.reflection_matrix]
  exact axis_error p q he h

end CoulombDynamics.Uniform.Rotation
