module

public import CoulombDynamics.Model.Exchange
public import CoulombDynamics.Frame.Duhamel
public import CoulombDynamics.Fermion.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Free evolution and the two output conventions

Time in the interaction picture is measured from a fixed origin. Its
propagator between cuts generally depends on both endpoints.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Model

open Matrix CoulombDynamics.Frame Fermion
open scoped Matrix.Norms.L2Operator

variable {n m g : ℕ}

def orbitalEnergy (p : Parameters) (x : Record m g) : ℝ :=
  (2 * Real.pi ^ 2 / p.side ^ 2) * sq (idx x.1)

theorem kinetic_eq_sum (p : Parameters) (x : Config n m g) :
    kinetic p x = ∑ i, orbitalEnergy p (x i) := by
  simp only [kinetic, orbitalEnergy, Finset.mul_sum]

def free (p : Parameters) (t : ℝ) : Op n m g := evolve (A p) t

def lab (p : Parameters) (t : ℝ) : Op n m g := evolve (H p) t

def interaction (p : Parameters) (t : ℝ) : Op n m g := free p (-t) * lab p t

def interactionPotential (p : Parameters) (t : ℝ) : Op n m g :=
  free p (-t) * V p * free p t

def orbitalPhase (p : Parameters) (t : ℝ) (x : Record m g) : ℂ :=
  Complex.exp (-(Complex.I * (t : ℂ)) * orbitalEnergy p x)

theorem free_diagonal (p : Parameters) (t : ℝ) :
    (free p t : Op n m g) = diagonal (fun x => ∏ i, orbitalPhase p t (x i)) := by
  rw [free, evolve_eq, A, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  simp only [Pi.smul_apply, smul_eq_mul, kinetic_eq_sum, Complex.ofReal_sum, Finset.mul_sum,
    orbitalPhase, Complex.exp_sum]

@[simp] theorem free_zero (p : Parameters) : (free p 0 : Op n m g) = 1 :=
  flow_zero _

@[simp] theorem lab_zero (p : Parameters) : (lab p 0 : Op n m g) = 1 :=
  flow_zero _

@[simp] theorem interaction_zero (p : Parameters) : (interaction p 0 : Op n m g) = 1 := by
  simp [interaction]

theorem free_add (p : Parameters) (s t : ℝ) :
    (free p (s + t) : Op n m g) = free p s * free p t := flow_add _ s t

theorem lab_add (p : Parameters) (s t : ℝ) :
    (lab p (s + t) : Op n m g) = lab p s * lab p t := flow_add _ s t

theorem free_star (p : Parameters) (t : ℝ) :
    (free p t : Op n m g)ᴴ = free p (-t) :=
  flow_adjoint (skew_generator (A_hermitian p)) t

theorem lab_star (p : Parameters) (t : ℝ) :
    (lab p t : Op n m g)ᴴ = lab p (-t) :=
  flow_adjoint (skew_generator (H_hermitian p)) t

theorem free_unitary (p : Parameters) (t : ℝ) :
    (free p t : Op n m g) ∈ unitaryGroup _ ℂ :=
  evolve_unitary (A_hermitian p) t

theorem lab_unitary (p : Parameters) (t : ℝ) :
    (lab p t : Op n m g) ∈ unitaryGroup _ ℂ :=
  evolve_unitary (H_hermitian p) t

theorem interaction_unitary (p : Parameters) (t : ℝ) :
    (interaction p t : Op n m g) ∈ unitaryGroup _ ℂ :=
  (unitaryGroup _ ℂ).mul_mem (free_unitary p _) (lab_unitary p _)

theorem interactionPotential_hermitian (p : Parameters) (t : ℝ) :
    (interactionPotential p t : Op n m g).IsHermitian := by
  rw [IsHermitian, interactionPotential, conjTranspose_mul, conjTranspose_mul,
    free_star, free_star, neg_neg, (V_hermitian p).eq, mul_assoc]

theorem lab_deriv (p : Parameters) (t : ℝ) :
    HasDerivAt (lab p : ℝ → Op n m g) ((-Complex.I) • (H p * lab p t)) t := by
  rw [← smul_mul_assoc]
  exact flow_deriv' _ _

theorem free_deriv (p : Parameters) (t : ℝ) :
    HasDerivAt (free p : ℝ → Op n m g) ((-Complex.I) • (free p t * A p)) t := by
  rw [← mul_smul_comm]
  exact flow_deriv _ _

theorem interaction_deriv (p : Parameters) (t : ℝ) :
    HasDerivAt (interaction p : ℝ → Op n m g)
      ((-Complex.I) • (interactionPotential p t * interaction p t)) t := by
  have hd : HasDerivAt (fun r => (free p (-r) : Op n m g))
      (-((-Complex.I) • (free p (-t) * A p))) t := by
    simpa using! (free_deriv (n:=n) (m:=m) (g:=g) p (-t)).scomp t (hasDerivAt_id t).neg
  have hcancel : (free p t : Op n m g) * free p (-t) = 1 := by
    rw [← free_add, add_neg_cancel, free_zero]
  convert hd.mul (lab_deriv (n:=n) (m:=m) (g:=g) p t) using 1 <;> try rfl
  rw [interaction, interactionPotential, mul_assoc, ← mul_assoc (free p t), hcancel, one_mul]
  simp only [H, add_mul, mul_add, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add]
  abel

theorem permOp_free (p : Parameters) (π : Equiv.Perm (Fin n)) (t : ℝ) :
    permOp π (free p t : Op n m g) = free p t := by
  rw [free, evolve_eq, permOp_exp, map_smul, permOp_A]

theorem permOp_lab (p : Parameters) (π : Equiv.Perm (Fin n)) (t : ℝ) :
    permOp π (lab p t : Op n m g) = lab p t := by
  rw [lab, evolve_eq, permOp_exp, map_smul, permOp_H]

theorem permOp_interaction (p : Parameters) (π : Equiv.Perm (Fin n)) (t : ℝ) :
    permOp π (interaction p t : Op n m g) = interaction p t := by
  rw [interaction, map_mul, permOp_free, permOp_lab]

end CoulombDynamics.Model
