module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Lookup

/-!
# Reading classical source words without a quantum table
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Scan

open Execution Borrow

variable {I D : Type} {w : ℕ}

def classicalPort (D : Type) : (Empty ⊕ D ⊕ Empty) ↪ D where
  toFun
    | .inl e => e.elim
    | .inr (.inl j) => j
    | .inr (.inr e) => e.elim
  inj' := by
    rintro (e|j|u) (e'|j'|u') h <;> first | cases e | cases e' | cases u | cases u' | simp_all

variable [Fintype D] [Address D]

def addConstant (x : Bits D) : Code D :=
  Code.onWires (classicalPort D) (load (Source.literal ∘ x))

@[simp] theorem length_addConstant (x : Bits D) :
    (addConstant x).length = Fintype.card D := by
  simp [addConstant]

theorem addConstant_moves [DecidableEq D] (x y : Bits D) :
    Moves (addConstant x) y (y+x) := by
  apply Moves.onWires
  · unfold Moves
    convert load_sends (Source.literal ∘ x) (0 : Bits Empty) y (0 : Bits Empty) using 1 <;>
      funext j <;> rcases j with a|b|c <;> first | rfl | cases a | cases c
  · rw [rest_eq_iff]
    exact fun j h => False.elim (h ⟨.inr (.inl j),rfl⟩)

variable [Fintype I] [Address I]

def readClassical (e : I ↪ Word w) (f : I → Bits D) : Code (Port D w) :=
  lookup e (fun i => addConstant (f i))

theorem classical_length (e : I ↪ Word w) (f : I → Bits D) :
    (readClassical e f).length ≤ Fintype.card I * (10*w+2+5*Fintype.card D) :=
  lookup_length e _ (fun i => (length_addConstant (f i)).le)

variable [DecidableEq D]

theorem classical_moves (e : I ↪ Word w) (f : I → Bits D) (i : I) (x : Bits D) :
    Moves (readClassical e f) (triple x (e i) 0) (triple (x + f i) (e i) 0) :=
  lookup_moves e (fun j => addConstant (f j)) (fun j z => z + f j)
    (fun j => addConstant_moves (f j)) i x

theorem classical_illegal (e : I ↪ Word w) (f : I → Bits D) (b : Word w)
    (h : b ∉ Set.range e) (x : Bits D) :
    Moves (readClassical e f) (triple x b 0) (triple x b 0) :=
  lookup_miss e (fun j => addConstant (f j)) (fun j z => z + f j)
    (fun j => addConstant_moves (f j)) b h x

end CoulombDynamics.Workspace.Scan
