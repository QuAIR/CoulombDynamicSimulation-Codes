module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.TagQuery
public import CoulombDynamics.Leaf.Stream.Counted
public import CoulombDynamics.Leaf.LabelCounted

/-!
# Tagged sources for repeated controlled calls
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Layout

open Execution Workspace

set_option synthInstance.maxSize 2048

open Function.Embedding

variable {D A : Type} [Fintype D] [Address D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
    {p b n r d t : ℕ} {Q : Code (Query.Cell D A b)}

def stepTag (x : TagWalk n r d t Q) (ht : 1 ≤ t) (i : Fin (p+1)) (c : ℕ) :
    TagWalk n (Query.stepWork p b r) (d+4) (t+1) (step Q i c).code :=
  (Query.stepTag x ht i c).embed
    (Exact.insert (stepWires D (Fin b ⊕ A) p b c) (Query.step Q i c).Work)

def countTag (x : TagWalk n r d t Q) (ht : 1 ≤ t) (c : ℕ) (l : List (Fin (p+1))) :
    TagWalk n (l.length * positionWork (Fintype.card (Fin b ⊕ A)) p b r + 1)
      (d+4+l.length*2) (t+1) (counted Q c l).code := by
  induction l with
  | nil =>
    rw [counted]
    exact (TagWalk.leaf n (p:=[]) (w:=t+1) (le_refl 0) .nil).mono le_rfl (by simp) (by omega)
  | cons i l ih =>
    let u := TagWalk.leaf n
      (show (advance D (Fin b ⊕ A) p b c).code.length ≤ _ from
        gates_advance D (Fin b ⊕ A) p b c)
      ((advance_labelled D (Fin b ⊕ A) p b c).mono (Nat.succ_le_succ ht))
    let v := stepTag x ht i c
    rw [counted]
    refine ((((ih.embed (Exact.spread _ inr)).append (v.embed (Exact.spread _ inl))).embed
      (Exact.spread _ inr)).append (u.embed (Exact.spread _ inl))).mono le_rfl ?_ ?_
    · rw [List.length_cons, Nat.succ_mul]
      unfold positionWork
      omega
    · rw [List.length_cons]
      omega

def compressedTag (x : TagWalk n r d t Q) (ht : 1 ≤ t) (c : ℕ) (l : List (Fin (p+1))) :
    TagWalk n (l.length * positionWork (Fintype.card (Fin b ⊕ A)) p b r + 1)
      (d+4+l.length*2) (t+1) (compressed Q c l).code := by
  cases l with
  | nil =>
    rw [compressed]
    exact (TagWalk.leaf n (p:=[]) (w:=t+1) (le_refl 0) .nil).mono le_rfl (by simp) (by omega)
  | cons i l =>
    rw [compressed]
    refine (((countTag x ht c l).embed (Exact.spread _ inr)).append
      ((stepTag x ht i c).embed (Exact.spread _ inl))).mono le_rfl ?_ ?_
    · rw [List.length_cons, Nat.succ_mul]
      unfold positionWork
      omega
    · rw [List.length_cons]
      omega

def allTag (x : TagWalk n r d t Q) (ht : 1 ≤ t) (c p : ℕ) :
    TagWalk n ((p+1)*positionWork (Fintype.card (Fin b ⊕ A)) p b r+1)
      (d+4+(p+1)*2) (t+1) (allCalls Q c p).code :=
  (compressedTag x ht c (List.ofFn (id : Fin (p+1) → Fin (p+1)))).mono
    le_rfl (by simp) (by simp)

end CoulombDynamics.Leaf.Layout
