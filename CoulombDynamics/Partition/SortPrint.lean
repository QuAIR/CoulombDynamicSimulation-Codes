module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.SortWalk
public import CoulombDynamics.Workspace.Borrow.PrintBits

/-!
# Descriptions of the pulses in a complete stable sorting network
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing

open Execution Borrow

set_option synthInstance.maxSize 2048

theorem switching_printable (w : ℕ) (I : Type) [Fintype I] [Address I] :
    Code.Printable 2 (switching w I) :=
  (((Network.ge w).xorOut_printable.onWires pairKeys).mono (by decide : 1 ≤ 2)).append
    (atBit_printable (gateBit w) 1 (swapRows_printable (Cell w I)))

theorem sortCircuit_printable (k w : ℕ) (I : Type) [Fintype I] [Address I] :
    Code.Printable 2 (sortCircuit k w I) := by
  rw [← layerLoop]
  exact Code.Printable.flatMap _ (fun j =>
    across_printable (GateCursor.bus j) (fun _ => switching w I) (fun _ => switching_printable w I))

end CoulombDynamics.Workspace.Routing
