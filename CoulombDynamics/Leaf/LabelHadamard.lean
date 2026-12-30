module

public import CoulombDynamics.Leaf.Hadamard
public import CoulombDynamics.Execution.Labelled
public import CoulombDynamics.Execution.Address

/-!
# Rational sources for a bank of Hadamard pulses

The entries of the addressed wire type determine both the instruction
list and its labels. All wires use the same probability and reflection.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace

def hadamardLabel : Pulse.Label 1 Borrow.hadamard :=
  Pulse.Label.reflection (f:=⟨1,2⟩) (by unfold Uniform.Fraction.Fits; decide) (by
    norm_num [Uniform.Fraction.value, Borrow.hadamardAxis])

def hadamardOn_labelled {W : Type} (xs : List W) : Code.Labelled 1 (hadamardOn xs) :=
  ⟨xs.reverse.map (fun i => ⟨.one i Borrow.hadamard,hadamardLabel⟩),by
    rw [List.map_map]
    rfl⟩

def hadamard_labelled (W : Type) [Fintype W] [Address W] : Code.Labelled 1 (hadamardAll W) :=
  hadamardOn_labelled (Address.entries W)

end CoulombDynamics.Leaf
