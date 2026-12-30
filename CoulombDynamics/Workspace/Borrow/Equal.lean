module

public import CoulombDynamics.Workspace.Borrow.Prefix

/-!
# Clean equality controls

An arbitrary instruction list is controlled by equality of a second
register to a compile-time word. All prefix flags are then uncomputed.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Function.Embedding

variable {D W : Type} {w : ℕ}

def controlWire (i : W) : (D ⊕ Unit) ↪ (D ⊕ W) :=
  sumMap (Function.Embedding.refl D) ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

def atBit (i : W) (s : Bit) (q : Code D) : Code (D ⊕ W) :=
  Code.onWires (controlWire i) (Code.control s q)

theorem atBit_length (i : W) (s : Bit) (q : Code D) : (atBit i s q).length ≤ 5*q.length := by
  rw [atBit, Code.length_onWires]
  exact Code.length_control _ _

variable [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]

theorem atBit_active {q : Code D} {x y : Bits D} (hq : Moves q x y)
    {z : Bits W} {i : W} {s : Bit} (hi : z i = s) :
    Moves (atBit i s q) (Sum.elim x z) (Sum.elim y z) := by
  apply Moves.onWires
  · exact control_active q hi hi hq
  rw [rest_eq_iff]
  rintro (j|j) hj
  · exact False.elim (hj ⟨.inl j,rfl⟩)
  rfl

theorem atBit_inactive (q : Code D) (x : Bits D) {z : Bits W} {i : W} {s : Bit}
    (hi : z i ≠ s) : Moves (atBit i s q) (Sum.elim x z) (Sum.elim x z) := by
  apply Moves.onWires
  · exact control_inactive q hi
  rfl

theorem Moves.right {q : Code W} {x y : Bits W} (hq : Moves q x y) (z : Bits D) :
    Moves (Code.onWires inr q) (Sum.elim z x) (Sum.elim z y) :=
  Moves.onWires _ hq ((rest_right _ _).mpr rfl)

theorem Moves.left {q : Code W} {x y : Bits W} (hq : Moves q x y) (z : Bits D) :
    Moves (Code.onWires inl q) (Sum.elim x z) (Sum.elim y z) :=
  Moves.onWires _ hq ((rest_left _ _).mpr rfl)

def onEqual (q : Code D) (a : Word w) : Code (D ⊕ CheckWires w) :=
  Code.onWires inr (scan a w) ++
  atBit (.inr (Fin.last w)) 1 q ++
  Code.onWires inr (Code.inverse (scan a w))

omit [Fintype D] [DecidableEq D] in
theorem onEqual_length (q : Code D) (a : Word w) :
    (onEqual q a).length ≤ 10*w + 2 + 5*q.length := by
  simp only [onEqual, List.length_append, Code.length_onWires, Code.length_inverse,
    scan_length a le_rfl]
  have := atBit_length (W := CheckWires w) (.inr (Fin.last w)) 1 q
  omega

theorem onEqual_moves {q : Code D} {x y : Bits D} (hq : Moves q x y) (a b : Word w) :
    Moves (onEqual q a) (triple x b 0) (triple (if b = a then y else x) b 0) := by
  have h₁ := scan_moves a b le_rfl
  refine ((h₁.right x).append ?_).append (h₁.inverse.right (if b = a then y else x))
  split
  · rename_i he
    exact atBit_active hq ((flag_last a b).mpr he)
  rename_i he
  exact atBit_inactive q x (mt (flag_last a b).mp he)

end CoulombDynamics.Workspace.Borrow
