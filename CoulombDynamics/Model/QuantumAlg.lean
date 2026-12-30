module

public import CoulombDynamics.Model.Evolution
public import QuantumAlg.Core.Base.Hamiltonian
public import QuantumAlg.Components.Oracle.TimeEvolution

/-!
# The physical Hamiltonian as a Lean-QuantumAlg object

This register has just the legal states. The physical register with
redundant binary codes is handled separately in the execution model.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Model

open QuantumAlg

abbrev register (n m g : ℕ) : Register := ⟨Config n m g, inferInstance, inferInstance⟩

variable {n m g : ℕ}

def hamiltonian (p : Parameters) : Hamiltonian (register n m g) :=
  ⟨H p, H_hermitian p⟩

def kineticHamiltonian (p : Parameters) : Hamiltonian (register n m g) :=
  ⟨A p, A_hermitian p⟩

theorem lab_eq_timeEvolution (p : Parameters) (t : ℝ) :
    (lab p t : Op n m g) = timeEvolutionOp (R := register n m g) (hamiltonian p).val t :=
  Frame.evolve_eq (H p) t

theorem free_eq_timeEvolution (p : Parameters) (t : ℝ) :
    (free p t : Op n m g) =
      timeEvolutionOp (R := register n m g) (kineticHamiltonian p).val t :=
  Frame.evolve_eq (A p) t

theorem interaction_eq_timeEvolution (p : Parameters) (t : ℝ) :
    (interaction p t : Op n m g) =
      timeEvolutionOp (R := register n m g) (kineticHamiltonian p).val (-t) *
      timeEvolutionOp (R := register n m g) (hamiltonian p).val t := by
  rw [interaction, free_eq_timeEvolution, lab_eq_timeEvolution]

end CoulombDynamics.Model
