module

public import CoulombDynamics.Workspace.LabelArithmetic
public import CoulombDynamics.Workspace.Borrow.Bank

/-!
# Rational descriptions for a single paired extraction

The two-bit Boolean operations and the final Hadamard require height
one. Two additional controls select the pivot. The number of records
and the word length do not increase the pulse description height.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution
open CoulombDynamics.Uniform (Fraction)

variable {w : ℕ} {W : Type}

def addPivot_labelled (i j : Fin w) : Code.Labelled 1 (addPivot i j) := by
  unfold addPivot
  split
  · exact .nil
  exact twoBit_labelled _ _ _ _ _ _ _ _

def reduce_labelled (t i : Fin w) : Code.Labelled 1 (reduce t i) :=
  (Code.Labelled.flatMap _ (addPivot_labelled i)).append ((swapBits_labelled t i).onWires _)

def selected_labelled (t : Fin w) : Code.Labelled 3 (dispatch (reduce t)) := by
  unfold dispatch casesList
  apply Code.Labelled.flatMap
  intro i
  exact (((reduce_labelled t i).control 1).control 0).onWires _

def prepare_labelled (t : Fin w) : Code.Labelled 3 (prepare t) := by
  let hu : Code.Labelled 3 (xorWord w) := (load_labelled _).mono (by decide)
  let hs := (scan_labelled (0 : Word w) w).mono (show 1 ≤ 3 by decide)
  unfold prepare
  exact ((hu.append (hs.onWires _)).append ((selected_labelled t).onWires _)).append
    (hs.inverse.onWires _)

def hadamard_labelled : Pulse.Label 1 hadamard :=
  Pulse.Label.reflection (f:=⟨1,2⟩) (by unfold Fraction.Fits; decide)
    (by norm_num [Fraction.value,hadamardAxis])

def borrow_labelled (t : Fin w) {e : Pair w ↪ W} {s : Fin (w+1) ↪ W}
    (h : Apart e s) : Code.Labelled 3 (borrow t h) := by
  apply Code.Labelled.onWires
  apply (prepare_labelled t).append
  exact .cons (hadamard_labelled.mono (by decide)) (.cons (Pulse.Label.flip 3) .nil)

end CoulombDynamics.Workspace.Borrow
