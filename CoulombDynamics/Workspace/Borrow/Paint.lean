module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Blocks

/-!
# Conditional insertion of the static fields of a block
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution

variable {X Y I : Type} {n m w : ℕ} [Fintype I] [Address I] [DecidableEq I]

def literalAt (I : Type) : Empty ⊕ I ⊕ Empty ↪ I where
  toFun
    | .inl e => e.elim
    | .inr (.inl i) => i
    | .inr (.inr e) => e.elim
  inj' := by
    rintro (e|i|e) (g|j|g) h <;> first | cases e | cases g | simp_all

def literal (v : Bits I) : Code I :=
  Code.onWires (literalAt I) (load (fun i => .literal (v i)))

theorem literal_moves (v y : Bits I) : Moves (literal v) y (y+v) := by
  apply Moves.onWires
  · have hh : Moves (load (fun i => .literal (v i))) (triple (0 : Bits Empty) y (0 : Bits Empty))
        (triple 0 (y+v) 0) := load_sends _ _ _ _
    convert hh using 1 <;> funext i <;> rcases i with e|i|e <;> first | cases e | rfl
  rw [rest_eq_iff]
  exact fun i hi => False.elim (hi ⟨.inr (.inl i),rfl⟩)

namespace Block

variable [Fintype X] [DecidableEq X] (d : Y → Bits I) (b : Block n X m Y)

abbrev PaintWires (n : ℕ) (I X : Type) (m : ℕ) :=
  Routing.ControlledWires (Fin n × I) X m

def state (m : ℕ) (x : Bits X) (u : Fin n → Bits I) : Bits (PaintWires n I X m) :=
  triple (Function.uncurry u) x 0

def insertAt (i : Fin n) : Code (PaintWires n I X m) :=
  (b.test i).control (Code.onWires (recordAt I i) (literal (d (b.item i))))

def paint : Code (PaintWires n I X m) := sweep (insertAt d b)

omit [DecidableEq I] in
theorem paint_length :
    (paint d b).length ≤ n*(4*m+2+5*Fintype.card I) := by
  have h (i : Fin n) : (insertAt d b i).length ≤ 4*m+2+5*Fintype.card I := by
    refine ((b.test i).control_length _).trans_eq ?_
    rw [Code.length_onWires,literal,Code.length_onWires,load_length]
  exact (flatMap_cost _ h (Address.entries _)).trans_eq (by simp)

def piece (x : Bits X) (i : Fin n) : Bits I :=
  if (b.test i).bit x = 1 then d (b.item i) else 0

theorem insertAt_moves (i : Fin n) (x : Bits X) (u : Fin n → Bits I) :
    Moves (insertAt d b i) (state m x u) (state m x (Function.update u i (u i + piece d b x i))) := by
  by_cases h : (b.test i).bit x = 1
  · rw [piece,ite_eq_left h]
    apply (b.test i).active x h
    apply Moves.onWires
    · change Moves _ (u i) (Function.update u i (u i + d (b.item i)) i)
      rw [Function.update_self]
      exact literal_moves _ _
    rw [rest_eq_iff]
    rintro ⟨j,t⟩ hj
    have hn : j ≠ i := by rintro rfl; exact hj ⟨t,rfl⟩
    exact congrFun (Function.update_of_ne hn _ _) t
  rw [piece,ite_eq_right h,add_zero,Function.update_eq_self]
  exact (b.test i).idle x h _ _

theorem paint_moves (x : Bits X) (u : Fin n → Bits I) :
    Moves (paint d b) (state m x u) (state m x (fun i => u i + piece d b x i)) := by
  have hh (l : List (Fin n)) (hl : l.Nodup) (y : Fin n → Bits I) :
      Moves (sequential (insertAt d b) l) (state m x y)
        (state m x (fun i => y i + if i ∈ l then piece d b x i else 0)) := by
    induction l generalizing y with
    | nil => simp [sequential]
    | cons i l ih =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
      let z := Function.update y i (y i + piece d b x i)
      have he : (fun j => z j + if j ∈ l then piece d b x j else 0) =
          fun j => y j + if j ∈ i::l then piece d b x j else 0 := by
        funext j
        by_cases hj : j = i <;> simp [z,hj,hi]
      have ht := ih hl z
      rw [he] at ht
      exact (insertAt_moves d b i x y).append ht
  simpa [paint,sweep,sequential] using hh (Address.entries _) (Address.nodup _) u

end Block
end CoulombDynamics.Workspace.Borrow
