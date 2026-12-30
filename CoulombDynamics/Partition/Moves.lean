module

public import CoulombDynamics.Partition.Equality

/-!
# Reversible staging with disjoint private workspaces
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Procedure

open Execution
open scoped Classical

variable {D α X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
  {x y z : Bits D} {p q : Procedure D}

def Moves (p : Procedure D) (x y : Bits D) :=
  Sends p.program (pad D _ x) (pad D _ y)

omit [DecidableEq D] in
theorem Moves.changeEq {i j : DecidableEq D} (h : @Moves D _ i p x y) :
    @Moves D _ j p x y := by
  cases Subsingleton.elim i j
  exact h

theorem Moves.idle (hp : p.Moves 0 0) : p.Idle := by
  have he : pad D p.Aux 0 = 0 := by funext i; cases i <;> rfl
  unfold Moves at hp
  rwa [he] at hp

theorem Moves.onWires (hp : p.Moves x y) (j : p.Aux ↪ X) :
    Sends (Program.onWires (wires j) p.program) (pad D X x) (pad D X y) := by
  let e : Unit ↪ Bits D := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim ..⟩
  let d : Unit ↪ Bits D := ⟨fun _ => y,fun _ _ _ => Subsingleton.elim ..⟩
  exact MovesOn.onWires (show p.MovesOn e d from fun _ => hp) j ()

theorem Moves.serial (hp : p.Moves x y) (hq : q.Moves y z) : (p.serial q).Moves x z :=
  (hp.onWires Function.Embedding.inl).append (hq.onWires Function.Embedding.inr)

variable (p) (e : α ↪ Bits D) (f : α → Bits D) (h : ∀ a, p.Moves (e a) (f a))

def result : α ↪ Bits D where
  toFun := f
  inj' a b he := by
    apply (e.trans (pad D p.Aux)).injective
    apply CleanMap.ket_injective
    have ha := Sends.inverse (h a)
    rw [he] at ha
    exact ha.symm.trans (Sends.inverse (h b))

theorem moves_result : p.MovesOn e (p.result e f h) := h

end CoulombDynamics.Partition.Procedure
