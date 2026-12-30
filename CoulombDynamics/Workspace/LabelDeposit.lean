module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Deposited
public import CoulombDynamics.Workspace.Borrow.PrintBits
public import CoulombDynamics.Uniform.Stream.Pass
public import CoulombDynamics.Execution.Scheduled

/-!
# Literal deposits as labelled gate blocks
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Deposit

open Execution Model Borrow Routing

variable {D W : Type} [Fintype W] [Address W] [Fintype D] [Address D] {n t : ℕ}

def pulse_labelled (b : Bit) : Code.Labelled 1 (pulse b) := by
  unfold pulse
  split
  · exact .nil
  exact .cons (.flip _) .nil

def load_labelled (j : D ↪ W) (a : Bits W) : Code.Labelled 1 (load j a) :=
  ((across_labelled _ _ (fun _ => pulse_labelled _)).onWires _).append
    ((swapRows_labelled _).onWires _)

end CoulombDynamics.Workspace.Deposit
