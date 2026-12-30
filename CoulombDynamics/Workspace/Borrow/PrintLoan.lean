module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.PrintArithmetic
public import CoulombDynamics.Workspace.Borrow.Bank

/-!
# Printable paired extraction

The two-bit Boolean operations and the final Hadamard require height
one. Two additional controls select the pivot. The number of records
and the word length do not increase the pulse description height.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution
open CoulombDynamics.Uniform (Height)

variable {w : ℕ} {I W : Type}

theorem addPivot_printable (i j : Fin w) : Code.Printable 1 (addPivot i j) := by
  unfold addPivot
  split
  · exact .nil
  exact twoBit_printable _ _ _ _ _ _ _ _

theorem reduce_printable (t i : Fin w) : Code.Printable 1 (reduce t i) :=
  (Code.Printable.flatMap _ (addPivot_printable i)).append ((swapBits_printable t i).onWires _)

theorem selected_printable (t : Fin w) : Code.Printable 3 (dispatch (reduce t)) := by
  unfold dispatch casesList
  apply Code.Printable.flatMap
  intro i
  exact (((reduce_printable t i).control 1).control 0).onWires _

theorem prepare_printable (t : Fin w) : Code.Printable 3 (prepare t) := by
  have hu : Code.Printable 3 (xorWord w) := (load_printable _).mono (by decide)
  have hs := (scan_printable (0 : Word w) w).mono (show 1 ≤ 3 by decide)
  unfold prepare
  exact ((hu.append (hs.onWires _)).append ((selected_printable t).onWires _)).append
    (hs.inverse.onWires _)

theorem hadamard_printable : Pulse.Printable 1 hadamard := by
  have ht : Height 1 2 := by simpa using Height.of_nat (w:=1) 2 (by decide)
  exact ⟨(Height.one 0).div ht,Scaled.pi _⟩

theorem borrow_printable (t : Fin w) {e : Pair w ↪ W} {s : Fin (w+1) ↪ W}
    (h : Apart e s) : Code.Printable 3 (borrow t h) := by
  apply Code.Printable.onWires
  apply (prepare_printable t).append
  exact .cons (hadamard_printable.mono (by decide)) (.cons (Pulse.Printable.flip 3) .nil)

theorem Bank.collect_printable [Fintype I] [Address I] (B : Bank I W w) (t : Fin w) :
    Code.Printable 3 (B.collect t) := by
  unfold collect loan
  exact Code.Printable.flatMap _ (fun i => borrow_printable t (B.disjoint i))

end CoulombDynamics.Workspace.Borrow
