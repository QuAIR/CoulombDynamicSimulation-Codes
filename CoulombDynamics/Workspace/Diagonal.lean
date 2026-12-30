module

public import CoulombDynamics.Workspace.Quadratic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Diagonal routines on an encoded subspace
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution Matrix

open scoped Matrix.Norms.L2Operator

theorem cis_sub_le (s t : ℝ) : ‖cis s - cis t‖ ≤ |s-t| := by
  have h : cis s - cis t = (cis (s-t) - 1) * cis t := by
    rw [sub_mul, ← cis_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_cis, mul_one, cis, mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable {W α : Type} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]

theorem phase_matrix (e : α ↪ Bits W) (p : Code W) (t : α → ℝ)
    (h : ∀ x, Phases p (e x) (t x)) :
    Code.eval p * encode e = encode e * diagonal (fun x => cis (t x)) := by
  ext i j
  have hj := congrFun (h j).eval i
  rw [mulVec_ket, Pi.smul_apply, smul_eq_mul, ket_apply] at hj
  rw [mul_diagonal, Matrix.mul_apply]
  simp [hj]

theorem phase_clean (e : α ↪ Bits W) (p : Code W) (t : α → ℝ)
    (h : ∀ x, Phases p (e x) (t x)) :
    Clean e (fun _ => True) (Code.compile p) (diagonal (fun x => cis (t x))) 0 := by
  apply Clean.of_operator
  rw [← Code.eval, phase_matrix e p t h, sub_self, norm_zero]

omit [DecidableEq W] [Fintype W] in
theorem diagonal_cis_bound {s t : α → ℝ} {ε : ℝ} (he : 0 ≤ ε) (h : ∀ x, |s x-t x| ≤ ε) :
    ‖diagonal (fun i => cis (s i)) - diagonal (fun i => cis (t i))‖ ≤ ε := by
  rw [diagonal_sub, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg he]
  intro x
  exact (cis_sub_le _ _).trans (h x)

end CoulombDynamics.Workspace
