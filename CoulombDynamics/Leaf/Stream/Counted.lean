module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Stream.Query

/-!
# Iterating controlled calls with reusable signal registers
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Leaf.Layout

open Execution Workspace

set_option synthInstance.maxSize 2048

open Function.Embedding

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
    {p b n r d : ℕ} {Q : Code (Query.Cell D A b)}

def stepWalk (x : Uniform.Walk n r d Q) (i : Fin (p+1)) (c : ℕ) :
    Uniform.Walk n (Query.stepWork p b r) (d+4) (step Q i c).code :=
  (Query.stepWalk x i c).embed
    (Exact.insert (stepWires D (Fin b ⊕ A) p b c) (Query.step Q i c).Work)

def positionWork (s p b r : ℕ) := advanceGates s p + Query.stepWork p b r + 3

def countWalk (x : Uniform.Walk n r d Q) (c : ℕ) (l : List (Fin (p+1))) :
    Uniform.Walk n (l.length * positionWork (Fintype.card (Fin b ⊕ A)) p b r + 1)
      (d+4+l.length*2) (counted Q c l).code := by
  induction l with
  | nil =>
    rw [counted]
    exact (Uniform.Walk.leaf n (p:=[]) (le_refl 0)).mono le_rfl (by simp) (by omega)
  | cons i l ih =>
    let u := Uniform.Walk.leaf n
      (show (advance D (Fin b ⊕ A) p b c).code.length ≤ _ from
        gates_advance D (Fin b ⊕ A) p b c)
    let v := stepWalk x i c
    rw [counted]
    refine ((((ih.embed (Exact.spread _ inr)).append (v.embed (Exact.spread _ inl))).embed
      (Exact.spread _ inr)).append (u.embed (Exact.spread _ inl))).mono le_rfl ?_ ?_
    · rw [List.length_cons, Nat.succ_mul]
      unfold positionWork
      omega
    · rw [List.length_cons]
      omega

def compressedWalk (x : Uniform.Walk n r d Q) (c : ℕ) (l : List (Fin (p+1))) :
    Uniform.Walk n (l.length * positionWork (Fintype.card (Fin b ⊕ A)) p b r + 1)
      (d+4+l.length*2) (compressed Q c l).code := by
  cases l with
  | nil =>
    rw [compressed]
    exact (Uniform.Walk.leaf n (p:=[]) (le_refl 0)).mono le_rfl (by simp) (by omega)
  | cons i l =>
    rw [compressed]
    refine (((countWalk x c l).embed (Exact.spread _ inr)).append
      ((stepWalk x i c).embed (Exact.spread _ inl))).mono le_rfl ?_ ?_
    · rw [List.length_cons, Nat.succ_mul]
      unfold positionWork
      omega
    · rw [List.length_cons]
      omega

def allWalk (x : Uniform.Walk n r d Q) (c p : ℕ) :
    Uniform.Walk n ((p+1)*positionWork (Fintype.card (Fin b ⊕ A)) p b r+1)
      (d+4+(p+1)*2) (allCalls Q c p).code :=
  (compressedWalk x c (List.ofFn (id : Fin (p+1) → Fin (p+1)))).mono
    le_rfl (by simp) (by simp)

end CoulombDynamics.Leaf.Layout
