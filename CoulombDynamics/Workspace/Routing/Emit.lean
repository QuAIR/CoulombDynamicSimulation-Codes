module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Postorder
public import CoulombDynamics.Workspace.Routing.Stride

/-!
# Streaming the stable partition in postorder

Every internal node emits a single fuse operation. Only the data
addresses acquire a segment offset, while all nodes reuse the same
scratch bank in both directions.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing

open Execution
set_option synthInstance.maxSize 2048

variable {n l u m w : ℕ} {I X : Type}

theorem subarray_trans (e : Fin l ↪ Fin u) (f : Fin u ↪ Fin n) :
    (subarray (I:=I) (X:=X) (m:=m) (w:=w) e).trans (subarray f) = subarray (e.trans f) := by
  apply Function.Embedding.ext
  rintro (⟨i,x⟩|x) <;> rfl

theorem subarray_refl (p : Code (ArrayWires n I X m w)) :
    Code.onWires (subarray (Segment.full n).addr) p = p := by
  unfold Code.onWires
  have he (i : Fin n) : (Segment.full n).addr i = i := Fin.ext (Nat.zero_add _)
  have hw (q : ArrayWires n I X m w) :
      subarray (I:=I) (X:=X) (m:=m) (w:=w) (Segment.full n).addr q = q := by
    rcases q with ⟨i,x⟩|x
    · change Sum.inl ((Segment.full n).addr i,x) = _
      rw [he]
    rfl
  have he' : subarray (I:=I) (X:=X) (m:=m) (w:=w) (Segment.full n).addr =
      Function.Embedding.refl _ := Function.Embedding.ext hw
  erw [he']
  conv => rhs; rw [← List.map_id p]
  apply List.map_congr_left
  intro a _
  cases a <;> rfl

namespace Segment

variable [Fintype X] [DecidableEq X] (I : Type) [Fintype I] [Address I] (w : ℕ) (s : Fin n → Guard X m)

def emit (v : Segment n) : Code (ArrayWires n I X m w) :=
  if h : 1 < v.width then
    letI : NeZero v.width := ⟨by omega⟩
    let u := halfBound v.width
    let f := s ∘ v.addr
    Code.onWires (subarray v.addr) (fuse (n:=v.width) (f ∘ firstAt u) (f ∘ lastAt u) w I)
  else []

theorem cost (v : Segment n) :
    (emit I w s v).length ≤ v.width * fuseCost m w (Fintype.card I) := by
  unfold emit
  split
  · let _ : NeZero v.width := ⟨by omega⟩
    rw [Code.length_onWires]
    exact fuse_length _ _ (halfBound _) _ _
  simp

theorem tree (k : ℕ) (v : Segment n) :
    Code.onWires (subarray v.addr) (partitionTree w I k v.width (s ∘ v.addr)) =
    (nodes k v).flatMap (emit I w s) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    by_cases h : 1 < v.width
    · rw [partitionTree,dite_eq_left h,nodes,ite_eq_left h]
      simp only [List.flatMap_append,List.flatMap_singleton]
      rw [← ih v.left,← ih v.right]
      have hr : (s ∘ v.addr) ∘ lastAt (halfBound v.width) = s ∘ v.right.addr := by
        rw [← right_addr]
        rfl
      have app {U W : Type} (e : U ↪ W) (p q : Code U) :
          Code.onWires e (p ++ q) = Code.onWires e p ++ Code.onWires e q :=
        List.map_append
      rw [emit,dite_eq_left h]
      simp only [app,remap_twice,subarray_trans,hr,left_addr,right_addr]
      rfl
    rw [partitionTree,dite_eq_right h,nodes,ite_eq_right h]
    rfl

theorem flat (h : n ≤ 2^w) :
    partition w I s = (List.finRange (n-1)).flatMap fun j =>
      emit I w s (locate w (full n) j.val) := by
  have ht := tree I w s w (full n)
  have hf : s ∘ (full n).addr = s := by
    funext i
    exact congrArg s (Fin.ext (Nat.zero_add _))
  rw [hf] at ht
  change Code.onWires (subarray (full n).addr) (partitionTree w I w n s) = _ at ht
  erw [subarray_refl,table (full n) h,List.flatMap_map] at ht
  exact ht

end Segment
end CoulombDynamics.Workspace.Routing
