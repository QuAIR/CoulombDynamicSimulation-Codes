module

public import CoulombDynamics.Workspace.Borrow.Guidance
public import CoulombDynamics.Workspace.Borrow.Residence

/-!
# Wire maps for the two header passes and the payload switches
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Function.Embedding CoulombDynamics.Partition
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1200000

variable {J X R T A : Type} {n S w m g : ℕ}

abbrev WindowArea (J X R T : Type) (S w m g : ℕ) :=
  Area J (RecordWires m g) X (Window.Array S w m g) R T

def emptyRows (y : Bits (Guide S w)) : Bits (Window.Array S w m g)
  | (i,.inl h) => y (i,.inl h)
  | (i,.inr (b,.inl p)) => y (i,.inr (b,p))
  | (_,.inr (_,.inr _)) => 0

theorem empty_zero :
    (emptyRows (0 : Bits (Guide S w)) : Bits (Window.Array S w m g)) = 0 := by
  funext i
  rcases i with ⟨i,h|⟨b,p|p⟩⟩ <;> rfl

theorem empty_guide (y : Bits (Guide S w)) :
    emptyRows y ∘ guideAt S w m g = y := by
  funext i
  rcases i with ⟨i,h|⟨b,p⟩⟩ <;> rfl

theorem empty_fields (y : Bits (Guide S w)) :
    Packing.fields (emptyRows y : Bits (Window.Array S w m g)) = 0 := by
  funext i k
  rfl

def atInfo (j : A ↪ T) : Guide S w ⊕ X ⊕ A ↪ WindowArea J X R T S w m g where
  toFun
    | .inl i => .inr (.inl (.inl (guideAt _ _ _ _ i)))
    | .inr (.inl i) => .inl (.inr i)
    | .inr (.inr i) => .inr (.inr (j i))
  inj' := by
    rintro (i|i|i) (k|k|k) h <;> simp_all

def atPatch (j : Routing.Pool (rowCost w) ↪ T) :
    Patch.Lines J (Places S) (RecordWires m g) (Guide S w) (rowCost w) ↪
      WindowArea J X R T S w m g where
  toFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr i) => .inr (.inl (.inl (dataAt _ _ _ _ i)))
    | .inr (.inl i) => .inr (.inl (.inl (guideAt _ _ _ _ i)))
    | .inr (.inr i) => .inr (.inr (j i))
  inj' := by
    rintro ((i|i)|i|i) ((k|k)|k|k) h <;> simp_all
    · exact apart_data_guide _ _ h
    exact apart_data_guide _ _ h.symm

variable [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]

theorem atInfo_moves [Fintype A] [DecidableEq A] (R : Type) [Fintype R] [DecidableEq R]
    (j : A ↪ T) (x : J → Bits (RecordWires m g)) (z : Bits X) {a b : Bits (Guide S w)}
    {p : Code (Guide S w ⊕ X ⊕ A)} (h : Moves p (triple a z 0) (triple b z 0)) :
    Moves (Code.onWires (atInfo j) p) (waiting x z (emptyRows a) : Bits (WindowArea J X R T S w m g))
      (waiting x z (emptyRows b)) := by
  apply Moves.onWires
  · convert h using 1 <;> funext i <;> rcases i with ⟨i,k|⟨u,v⟩⟩|i|i <;> rfl
  rw [rest_eq_iff]
  rintro (i|(⟨i,h|⟨b,p|p⟩⟩|i)|i) hi
  · rfl
  · exact False.elim (hi ⟨.inl (i,.inl h),rfl⟩)
  · exact False.elim (hi ⟨.inl (i,.inr (b,p)),rfl⟩)
  · rfl
  · rfl
  rfl

theorem atPatch_moves (R : Type) [Fintype R] [DecidableEq R]
    (j : Routing.Pool (rowCost w) ↪ T) {x y : J → Bits (RecordWires m g)} (z : Bits X)
    (u : Bits (Window.Array S w m g)) {a : Bits (Guide S w)} (he : u ∘ guideAt S w m g = a)
    {p : Code (Patch.Lines J (Places S) (RecordWires m g) (Guide S w) (rowCost w))}
    (h : Moves p (Patch.wires (rowCost w) a x 0) (Patch.wires (rowCost w) a y (Packing.fields u))) :
    Moves (Code.onWires (atPatch j) p) (waiting x z (emptyRows a) : Bits (WindowArea J X R T S w m g))
      (waiting y z u) := by
  subst a
  apply Moves.onWires
  · convert h using 1 <;> funext i <;>
      rcases i with (i|⟨⟨i,b⟩,q⟩)|⟨i,k|⟨s,t⟩⟩|i <;> rfl
  rw [rest_eq_iff]
  rintro ((i|i)|(⟨i,h|⟨b,p|p⟩⟩|i)|i) hi
  · exact False.elim (hi ⟨.inl (.inl i),rfl⟩)
  · rfl
  · rfl
  · rfl
  · exact False.elim (hi ⟨.inl (.inr ((i,b),p)),rfl⟩)
  · rfl
  rfl

end CoulombDynamics.Workspace.Borrow
