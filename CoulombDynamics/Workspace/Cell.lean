module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Lookup
public import CoulombDynamics.Workspace.InPlace

/-!
# Copying out or exchanging a single record
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Scan

open Execution Borrow Network

variable {I D : Type}

abbrev Rows (I D : Type) := I × D
abbrev Buffer (I D : Type) := Rows I D ⊕ D

def target (D : Type) (i : I) : (D ⊕ D ⊕ Empty) ↪ Buffer I D where
  toFun
    | .inl d => .inl (i,d)
    | .inr (.inl d) => .inr d
    | .inr (.inr e) => e.elim
  inj' := by
    rintro (i|j|e) (i'|j'|e') h <;> first | cases e | cases e' | simp_all

def row (x : Bits (Rows I D)) (i : I) : Bits D := fun d => x (i,d)

def write [DecidableEq I] (x : Bits (Rows I D)) (i : I) (y : Bits D) :
    Bits (Rows I D) := fun a => if a.1 = i then y a.2 else x a

theorem zero_sum {A B : Type} :
    (0 : Bits (A ⊕ B)) = Sum.elim (0 : Bits A) (0 : Bits B) := by
  funext i
  cases i <;> rfl

theorem elim_eta {A B : Type} (x : Bits (A ⊕ B)) :
    Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
  funext i
  cases i <;> rfl

theorem add_twice (x y : Bits D) : x + y + y = x := by
  funext i
  exact bit_involution _ _

variable [Fintype D] [Address D] [DecidableEq D]

def clone (D : Type) [Fintype D] [Address D] : Code (D ⊕ D ⊕ Empty) := load Source.wire

theorem clone_moves (x y : Bits D) :
    Moves (clone D) (triple x y 0) (triple x (y+x) 0) :=
  load_sends Source.wire x y 0

def exchange (D : Type) [Fintype D] [Address D] : Code (D ⊕ D ⊕ Empty) :=
  clone D ++ Code.onWires turn (clone D) ++ clone D

theorem exchange_moves (x y : Bits D) :
    Moves (exchange D) (triple x y 0) (triple y x 0) := by
  have he : x + (y + x) = y := by rw [add_comm x, add_twice]
  have hf : y+x+y = x := by rw [add_comm y, add_twice]
  have h := turn_moves (clone_moves (y+x) x)
  rw [he] at h
  have h' := clone_moves y (y+x)
  rw [hf] at h'
  exact ((clone_moves x y).append h).append h'

def readOne (D : Type) [Fintype D] [Address D] (i : I) := Code.onWires (target D i) (clone D)
def swapOne (D : Type) [Fintype D] [Address D] (i : I) := Code.onWires (target D i) (exchange D)

omit [DecidableEq D] in
@[simp] theorem readOne_length (i : I) : (readOne D i).length = Fintype.card D := by
  simp [readOne, clone]

omit [DecidableEq D] in
@[simp] theorem swapOne_length (i : I) : (swapOne D i).length = 3*Fintype.card D := by
  simp only [swapOne, exchange, clone, List.length_append, Code.length_onWires, load_length]
  omega

variable [DecidableEq I] [Fintype I]

theorem readOne_moves (i : I) (x : Bits (Rows I D)) (y : Bits D) :
    Moves (readOne D i) (Sum.elim x y) (Sum.elim x (y + row x i)) := by
  apply Moves.onWires
  · convert clone_moves (row x i) y using 1 <;> funext j <;>
      rcases j with k|d|e <;> first | rfl | cases e
  · rw [rest_eq_iff]
    rintro (j|d) h
    · rfl
    · exact False.elim (h ⟨.inr (.inl d),rfl⟩)

theorem swapOne_moves (i : I) (x : Bits (Rows I D)) (y : Bits D) :
    Moves (swapOne D i) (Sum.elim x y) (Sum.elim (write x i y) (row x i)) := by
  apply Moves.onWires
  · convert exchange_moves (row x i) y using 1
    · funext j
      rcases j with k|d|e <;> first | rfl | cases e
    · funext j
      rcases j with k|d|e
      · change write x i y (i,k) = y k
        simp [write]
      · rfl
      · exact e.elim
  · rw [rest_eq_iff]
    rintro (⟨j,d⟩|d) h
    · have hne : j ≠ i := by
        intro he
        subst j
        exact h ⟨.inl d,rfl⟩
      simp [write, hne]
    · exact False.elim (h ⟨.inr (.inl d),rfl⟩)

end CoulombDynamics.Workspace.Scan
