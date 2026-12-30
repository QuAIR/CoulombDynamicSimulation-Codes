module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Equal
public import CoulombDynamics.Workspace.Offset

/-!
# A Boolean control with reusable bounded scratch space

Only one control circuit is active at a time. Different address tests may
have different arithmetic networks. A common upper bound embeds their
temporary wires into the same pool.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow Function.Embedding

variable {X D : Type} [Fintype X] [DecidableEq X] {m : ℕ}

structure Guard (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) where
  net : Network X Unit
  size : net.size ≤ m

abbrev Pool (m : ℕ) := Unit ⊕ Fin (m+1)
abbrev ControlledWires (D X : Type) (m : ℕ) := D ⊕ X ⊕ Pool m

namespace Guard

variable (g : Guard X m)

def bit (x : Bits X) := g.net.run x ()

def poolAt : (X ⊕ Unit ⊕ Unit ⊕ g.net.Mem) ↪ X ⊕ Pool m :=
  sumMap (Function.Embedding.refl _) (sumMap (Function.Embedding.refl _)
    ((Address.number _).toEmbedding.trans (Fin.castLEEmb (by
      rw [Network.scratch_card, Fintype.card_unit]
      have := g.net.memory_le.trans g.size
      omega))))

def compute : Code (X ⊕ Pool m) := Code.onWires g.poolAt g.net.xorOut

def marked (x : Bits X) : Bits (X ⊕ Pool m) := triple x (g.net.run x) 0

theorem compute_moves (x : Bits X) : Moves g.compute (Sum.elim x 0) (g.marked x) := by
  apply Moves.onWires
  · convert g.net.cleanOut_moves x using 1 <;> funext i <;> rcases i with i|i|i <;> rfl
  rw [rest_eq_iff]
  rintro (i|i|i) h
  · rfl
  · exact False.elim (h ⟨.inr (.inl i),rfl⟩)
  rfl

theorem compute_length : g.compute.length ≤ 2*m+1 := by
  rw [compute,Code.length_onWires,Network.length_xorOut,Fintype.card_unit]
  have := g.net.cost_le.trans g.size
  omega

def control (q : Code D) : Code (ControlledWires D X m) :=
  Code.onWires inr g.compute ++ atBit (.inr (.inl ())) 1 q ++ Code.inverse (Code.onWires inr g.compute)

theorem control_length (q : Code D) : (g.control q).length ≤ 4*m+2+5*q.length := by
  rw [control,List.length_append,List.length_append,Code.length_inverse,Code.length_onWires]
  have := g.compute_length
  have := atBit_length (.inr (.inl ()) : X ⊕ Pool m) 1 q
  omega

variable [Fintype D] [DecidableEq D] {q : Code D} {y z : Bits D}

theorem active (x : Bits X) (h : g.bit x = 1) (hq : Moves q y z) :
    Moves (g.control q) (triple y x 0) (triple z x 0) :=
  by
    have hh : g.marked x (.inr (.inl ())) = 1 := h
    exact (((g.compute_moves x).right y).append (atBit_active (z:=g.marked x)
      (i:=Sum.inr (Sum.inl ())) (s:=1) hq hh)).append ((g.compute_moves x).right z).inverse

theorem idle (x : Bits X) (h : g.bit x ≠ 1) (q : Code D) (y : Bits D) :
    Moves (g.control q) (triple y x 0) (triple y x 0) :=
  by
    have hh : g.marked x (.inr (.inl ())) ≠ 1 := h
    exact (((g.compute_moves x).right y).append (atBit_inactive (z:=g.marked x)
      (i:=Sum.inr (Sum.inl ())) (s:=1) q y hh)).append ((g.compute_moves x).right y).inverse

end Guard

end CoulombDynamics.Workspace.Routing
