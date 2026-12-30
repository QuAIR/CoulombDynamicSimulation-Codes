module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Equal

/-!
# Clean control on a nonzero register
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Counter

open Execution Borrow Function.Embedding

variable {D A S : Type} {k : ℕ} [Fintype S] [Address S]

def orderWires : ((D ⊕ A) ⊕ CheckWires (Fintype.card S)) ↪
    (S ⊕ D ⊕ A ⊕ Fin (Fintype.card S + 1)) where
  toFun
    | .inl (.inl i) => .inr (.inl i)
    | .inl (.inr j) => .inr (.inr (.inl j))
    | .inr (.inl s) => .inl ((Address.number S).symm s)
    | .inr (.inr b) => .inr (.inr (.inr b))
  inj' := by
    rintro ((i|j)|s|b) ((i'|j')|s'|b') h <;> simp_all

def unlessZero (q : Code D) (k : ℕ) : Code (D ⊕ CheckWires k) :=
  Code.onWires inl q ++ onEqual (Code.inverse q) 0

theorem length_unlessZero (q : Code D) (k : ℕ) :
    (unlessZero q k).length ≤ 6*q.length + 10*k + 2 := by
  have h := onEqual_length (Code.inverse q) (0 : Word k)
  rw [Code.length_inverse] at h
  rw [unlessZero, List.length_append, Code.length_onWires]
  omega

variable [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [DecidableEq S]

theorem unlessZero_moves {q : Code D} {x y : Bits D} (h : Moves q x y) (s : Word k) :
    Moves (unlessZero q k) (triple x s 0) (triple (if s = 0 then x else y) s 0) :=
  (h.left (Sum.elim s 0)).append (onEqual_moves h.inverse 0 s)

def gated (S : Type) [Fintype S] [Address S] (q : Code (D ⊕ A)) :
    Code (S ⊕ D ⊕ A ⊕ Fin (Fintype.card S+1)) :=
  Code.onWires orderWires (unlessZero q _)

theorem gated_moves {q : Code (D ⊕ A)} {x y : Bits D}
    (h : Moves q (Sum.elim x 0) (Sum.elim y 0)) (s : Bits S) :
    Moves (gated S q) (triple s x 0) (triple s (if s = 0 then x else y) 0) := by
  apply Moves.onWires
  · let t : Word (Fintype.card S) := s ∘ (Address.number S).symm
    have he : t = 0 ↔ s = 0 := by
      refine ⟨fun h => ?_,by intro h; simp [t, h]⟩
      funext j
      simpa [t] using congrFun h (Address.number S j)
    have hu := unlessZero_moves h t
    have hi : (if t = 0 then Sum.elim x (0 : Bits A) else Sum.elim y 0) =
        Sum.elim (if s = 0 then x else y) 0 := by
      by_cases hs : s = 0 <;> simp [he, hs]
    rw [hi] at hu
    convert hu using 1 <;> funext j <;> rcases j with (i|a)|u|b <;> rfl
  · rw [rest_eq_iff]
    rintro (j|i|a|b) he
    · rfl
    · exact False.elim (he ⟨.inl (.inl i),rfl⟩)
    · rfl
    · rfl

end CoulombDynamics.Workspace.Counter
