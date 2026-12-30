module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Toggle

/-!
# Computing out of place with clean scratch space

Run the network, copy its result by bitwise addition in Fin 2, then reverse
the entire forward pass. The destination need not start at zero.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution Function.Embedding Borrow

variable {I O A : Type}

def stage : (I ⊕ O ⊕ A) ↪ (I ⊕ O ⊕ O ⊕ A) :=
  sumMap (Function.Embedding.refl I) inr

def output : (O ⊕ O ⊕ Empty) ↪ (I ⊕ O ⊕ O ⊕ A) where
  toFun
    | .inl j => .inr (.inr (.inl j))
    | .inr (.inl j) => .inr (.inl j)
    | .inr (.inr e) => e.elim
  inj' := by
    rintro (i|j|e) (i'|j'|e') h <;> first | cases e | cases e' | simp_all

variable [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]

def xorOut (p : Network I O) : Code (I ⊕ O ⊕ O ⊕ p.Mem) :=
  Code.onWires stage p.body ++ Code.onWires output (load Source.wire) ++
    Code.inverse (Code.onWires stage p.body)

theorem xorOut_printable (p : Network I O) : Code.Printable 1 p.xorOut :=
  ((p.printable.onWires _).append ((load_printable _).onWires _)).append
    (p.printable.onWires _).inverse

def xorOut_labelled (p : Network I O) : Code.Labelled 1 p.xorOut :=
  ((p.labelled.onWires _).append ((load_labelled _).onWires _)).append
    (p.labelled.onWires _).inverse

@[simp] theorem length_xorOut (p : Network I O) :
    p.xorOut.length = 2 * p.cost + Fintype.card O := by
  simp only [xorOut, cost, List.length_append, Code.length_onWires, load_length,
    Code.length_inverse]
  omega

theorem xorOut_moves (p : Network I O) (x : Bits I) (y : Bits O) :
    Moves p.xorOut (triple x y 0) (triple x (y + p.run x) 0) := by
  obtain ⟨g,hg⟩ := p.correct x
  let mid (z : Bits O) : Bits (I ⊕ O ⊕ O ⊕ p.Mem) := triple x z (Sum.elim (p.run x) g)
  have pass (z : Bits O) : Moves (Code.onWires stage p.body) (triple x z 0) (mid z) := by
    apply Moves.onWires
    · unfold Moves
      convert hg using 1
      · funext w
        rcases w with i|o|a <;> rfl
      · funext w
        rcases w with i|o|a <;> rfl
    · rw [rest_eq_iff]
      rintro (i|o|j|a) h
      · rfl
      · rfl
      · exact False.elim (h ⟨.inr (.inl j),rfl⟩)
      · exact False.elim (h ⟨.inr (.inr a),rfl⟩)
  have copy : Moves (Code.onWires output (load Source.wire)) (mid y) (mid (y + p.run x)) := by
    apply Moves.onWires
    · unfold Moves
      convert load_sends Source.wire (p.run x) y (0 : Bits Empty) using 1
      · funext w
        rcases w with i|j|e <;> first | rfl | cases e
      · funext w
        rcases w with i|j|e <;> first | rfl | cases e
    · rw [rest_eq_iff]
      rintro (i|o|j|a) h
      · rfl
      · exact False.elim (h ⟨.inr (.inl o),rfl⟩)
      · rfl
      · rfl
  exact ((pass y).append copy).append (pass _).inverse

theorem cleanOut_moves (p : Network I O) (x : Bits I) :
    Moves p.xorOut (triple x 0 0) (triple x (p.run x) 0) := by
  simpa only [zero_add] using p.xorOut_moves x 0

omit [Address O] in
@[simp] theorem scratch_card (p : Network I O) :
    Fintype.card (O ⊕ p.Mem) = Fintype.card O + p.memory := Fintype.card_sum

end CoulombDynamics.Workspace.Network
