module

public import CoulombDynamics.Leaf.TraceSelect

/-!
# The contracted Coulomb coefficient in polar form

Electronic and nuclear terms share one formula. Source coefficients
include the minus sign, and zero transfer is interpreted by total real
division. Only the reciprocal of pi is approximated.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model CoulombDynamics.Uniform
open CoulombDynamics.Workspace

namespace Polar

def flux (s : ℕ) (β c : ℝ) (y : Fin 3 → ℝ) (v : Lattice) : Polar :=
  ⟨(invPiSample s).down * β * c / Model.sq v, 0, -2 * ∑ k, (v k:ℝ) * y k⟩

theorem flux_phase (v : Lattice) (y : Fin 3 → ℝ) :
    cis (0+(-2 * ∑ k, (v k:ℝ) * y k)*Real.pi) = Model.phase v y := by
  rw [zero_add,cis,Model.phase,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_ofNat]
  congr 1
  ring

theorem flux_scale (s : ℕ) (p : Parameters) (c : ℝ) (v : Lattice) :
    (invPiSample s).down * p.side⁻¹ * c / Model.sq v =
      contraction s * (weight p v * c) := by
  by_cases hv : v = 0
  · subst v
    simp [Model.sq]
  · rw [weight,ite_eq_right hv,contraction]
    have hp := p.side_pos
    have hπ := Real.pi_pos
    have hsq := Model.sq_pos hv
    field_simp

theorem flux_models (s : ℕ) (p : Parameters) (c : ℝ) (y : Fin 3 → ℝ) (v : Lattice) :
    (flux s p.side⁻¹ c y v).Models s 1 ((weight p v:ℂ) * c * Model.phase v y) := by
  refine ⟨1,le_rfl,?_⟩
  simp only [flux,value,flux_phase,flux_scale,pow_one,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem electron_flux (s : ℕ) (p : Parameters) (v : Lattice) :
    (flux s p.side⁻¹ 1 0 v).Models s 1 (weight p v : ℂ) := by
  simpa [Model.phase] using flux_models s p 1 0 v

theorem source_flux (s : ℕ) (p : Parameters) (c : ℝ) (y : Fin 3 → ℝ) (v : Lattice) :
    (flux s p.side⁻¹ (-c) y v).Models s 1 (sourceAmp p c y v) := by
  simpa [sourceAmp] using flux_models s p (-c) y v

end Polar
end CoulombDynamics.Leaf
