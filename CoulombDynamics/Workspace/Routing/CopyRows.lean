module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Across
public import CoulombDynamics.Workspace.Routing.Reverse

/-!
# Bitwise copy and exchange at constant depth
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow

variable {A : Type} [Fintype A] [Address A] [DecidableEq A]

def copyRows (A : Type) [Fintype A] [Address A] : Code (A ⊕ A) :=
  across twins (fun _ => xorBit (.inr ()) (.inl ()) (by simp))

theorem copyRows_printable (A : Type) [Fintype A] [Address A] : Code.Printable 1 (copyRows A) :=
  across_printable _ _ (fun _ => xorBit_printable _ _ _)

def copyRows_labelled (A : Type) [Fintype A] [Address A] : Code.Labelled 1 (copyRows A) :=
  across_labelled _ _ (fun _ => xorBit_labelled _ _ _)

omit [DecidableEq A] in
theorem copyRows_length (A : Type) [Fintype A] [Address A] : (copyRows A).length = Fintype.card A := by
  simp [copyRows,across,length_sweep]

theorem copyRows_depth (A : Type) [Fintype A] [Address A] [DecidableEq A] :
    RunsIn (Code.compile (copyRows A)) 1 :=
  across_depth _ _ twins_apart (fun _ => le_rfl)

theorem swapRows_depth (A : Type) [Fintype A] [Address A] [DecidableEq A] :
    RunsIn (Code.compile (swapRows A)) 3 :=
  across_depth _ _ twins_apart (fun _ => swapBits_length _ _)

theorem copyRows_moves (x y : Bits A) :
    Moves (copyRows A) (Sum.elim x y) (Sum.elim x (y+x)) := by
  apply across_moves _ _ twins_apart
  · intro i
    let v : Bits (Unit ⊕ Unit) := Sum.elim (fun _ => x i) (fun _ => y i)
    convert xorBit_moves (.inr ()) (.inl ()) (by simp) v using 1
    · funext j
      cases j <;> rfl
    funext j
    rcases j with ⟨⟩|⟨⟩ <;> simp [v,twins]
  rintro (i|i) h
  · exact False.elim (h i ⟨.inl (),rfl⟩)
  exact False.elim (h i ⟨.inr (),rfl⟩)

theorem copyRows_zero (x : Bits A) :
    Moves (copyRows A) (Sum.elim x 0) (Sum.elim x x) := by
  simpa only [zero_add] using copyRows_moves x 0

end CoulombDynamics.Workspace.Routing
