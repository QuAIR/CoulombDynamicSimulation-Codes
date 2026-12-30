module

public import CoulombDynamics.Workspace.Bennett

/-!
# Replacing a register in place by a reversible Boolean computation
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution Borrow Function.Embedding

variable {I A B : Type}

def turn : (I ⊕ I ⊕ A) ↪ (I ⊕ I ⊕ A) where
  toFun
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr a) => .inr (.inr a)
  inj' := by
    rintro (i|j|a) (i'|j'|a') h <;> simp_all

def fresh : (I ⊕ I ⊕ A) ↪ (I ⊕ I ⊕ A ⊕ B) :=
  sumMap (Function.Embedding.refl I) (sumMap (Function.Embedding.refl I) inl)

def spare : (I ⊕ I ⊕ B) ↪ (I ⊕ I ⊕ A ⊕ B) :=
  sumMap (Function.Embedding.refl I) (sumMap (Function.Embedding.refl I) inr)

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem turn_moves {p : Code (I ⊕ I ⊕ A)} {x y u v : Bits I}
    (h : Moves p (triple x y 0) (triple u v 0)) :
    Moves (Code.onWires turn p) (triple y x 0) (triple v u 0) := by
  apply Moves.onWires
  · convert h using 1 <;> funext j <;> rcases j with i|j|a <;> rfl
  · rw [rest_eq_iff]
    rintro (i|j|a) he
    · exact False.elim (he ⟨.inr (.inl i),rfl⟩)
    · exact False.elim (he ⟨.inl j,rfl⟩)
    · rfl

theorem fresh_moves {p : Code (I ⊕ I ⊕ A)} {x y u v : Bits I}
    (h : Moves p (triple x y 0) (triple u v 0)) :
    Moves (Code.onWires (fresh (B:=B)) p) (triple x y 0) (triple u v 0) := by
  apply Moves.onWires
  · convert h using 1 <;> funext j <;> rcases j with i|j|a <;> rfl
  · rw [rest_eq_iff]
    rintro (i|j|a|b) he
    · exact False.elim (he ⟨.inl i,rfl⟩)
    · exact False.elim (he ⟨.inr (.inl j),rfl⟩)
    · rfl
    · rfl

theorem spare_moves {p : Code (I ⊕ I ⊕ B)} {x y u v : Bits I}
    (h : Moves p (triple x y 0) (triple u v 0)) :
    Moves (Code.onWires (spare (A:=A)) p) (triple x y 0) (triple u v 0) := by
  apply Moves.onWires
  · convert h using 1 <;> funext j <;> rcases j with i|j|a <;> rfl
  · rw [rest_eq_iff]
    rintro (i|j|a|b) he
    · exact False.elim (he ⟨.inl i,rfl⟩)
    · exact False.elim (he ⟨.inr (.inl j),rfl⟩)
    · rfl
    · rfl

abbrev Scratch (p q : Network I I) := I ⊕ (I ⊕ p.Mem) ⊕ (I ⊕ q.Mem)

variable [Address I]

def inPlace (p q : Network I I) : Code (I ⊕ Scratch p q) :=
  Code.onWires fresh p.xorOut ++ Code.onWires spare (Code.onWires turn (Code.inverse q.xorOut)) ++
    Code.onWires turn (load Source.wire) ++ Code.inverse (load Source.wire)

theorem copy_moves (x : Bits I) :
    Moves (load Source.wire : Code (I ⊕ I ⊕ A)) (triple x 0 0) (triple x x 0) := by
  simpa [Source.read] using! load_sends Source.wire x (0 : Bits I) (0 : Bits A)

theorem transfer_moves (p : Code (I ⊕ I ⊕ A)) (q : Code (I ⊕ I ⊕ B)) (x y : Bits I)
    (hp : Moves p (triple x 0 0) (triple x y 0))
    (hq : Moves q (triple y 0 0) (triple y x 0)) :
    Moves (Code.onWires fresh p ++ Code.onWires spare (Code.onWires turn (Code.inverse q)) ++
      Code.onWires turn (load Source.wire) ++ Code.inverse (load Source.wire) :
        Code (I ⊕ I ⊕ A ⊕ B)) (Sum.elim x 0) (Sum.elim y 0) := by
  have he : (0 : Bits (I ⊕ A ⊕ B)) = Sum.elim (0 : Bits I) (0 : Bits (A ⊕ B)) := by
    funext i
    cases i <;> rfl
  have h₁ := fresh_moves (B:=B) hp
  have h₂ := spare_moves (A:=A) (turn_moves hq.inverse)
  have h₃ := copy_moves (A:=A ⊕ B) y
  have h₄ := ((h₁.append h₂).append (turn_moves h₃)).append h₃.inverse
  rw [he]
  exact h₄

/-- The backward computation need only invert the forward computation
on the promised inputs. No condition is needed on other basis states. -/
theorem inPlace_moves (p q : Network I I) (x : Bits I) (h : q.run (p.run x) = x) :
    Moves (inPlace p q) (Sum.elim x 0) (Sum.elim (p.run x) 0) := by
  apply transfer_moves p.xorOut q.xorOut x (p.run x) (p.cleanOut_moves x)
  simpa only [h] using q.cleanOut_moves (p.run x)

@[simp] theorem length_inPlace (p q : Network I I) :
    (inPlace p q).length = 2*p.cost + 2*q.cost + 4*Fintype.card I := by
  simp only [inPlace, List.length_append, Code.length_onWires, length_xorOut,
    Code.length_inverse, load_length]
  omega

omit [Address I] in
theorem card_scratch (p q : Network I I) :
    Fintype.card (Scratch p q) = p.memory + q.memory + 3*Fintype.card I := by
  simp only [Scratch, Fintype.card_sum, memory]
  omega

end CoulombDynamics.Workspace.Network
