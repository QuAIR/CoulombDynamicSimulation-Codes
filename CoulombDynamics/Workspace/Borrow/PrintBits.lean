module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Execution.PrintableGates
public import CoulombDynamics.Workspace.Borrow.Equal
public import CoulombDynamics.Workspace.Routing.Across

/-!
# Pulse descriptions for controlled bit operations
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution

variable {W D : Type} {w : ℕ}

namespace Borrow

theorem atBit_printable (i : W) (s : Bit) {q : Code D} (h : Code.Printable w q) :
    Code.Printable (w+1) (atBit i s q) :=
  (h.control s).onWires _

theorem swapBits_printable [DecidableEq W] (i j : W) :
    Code.Printable 1 (swapBits i j) := by
  unfold swapBits
  split
  · exact .nil
  exact ((xorBit_printable _ _ _).append (xorBit_printable _ _ _)).append (xorBit_printable _ _ _)

end Borrow

namespace Routing

theorem swapRows_printable (I : Type) [Fintype I] [Address I] : Code.Printable 1 (swapRows I) :=
  across_printable _ _ (fun _ => Borrow.swapBits_printable _ _)

end Routing

namespace Borrow

def atBit_labelled (i : W) (s : Bit) {q : Code D} (h : Code.Labelled w q) :
    Code.Labelled (w+1) (atBit i s q) :=
  (h.control s).onWires _

def swapBits_labelled [DecidableEq W] (i j : W) :
    Code.Labelled 1 (swapBits i j) := by
  unfold swapBits
  split
  · exact .nil
  exact ((xorBit_labelled _ _ _).append (xorBit_labelled _ _ _)).append (xorBit_labelled _ _ _)

end Borrow

namespace Routing

def swapRows_labelled (I : Type) [Fintype I] [Address I] : Code.Labelled 1 (swapRows I) :=
  across_labelled _ _ (fun _ => Borrow.swapBits_labelled _ _)

end Routing

end CoulombDynamics.Workspace
