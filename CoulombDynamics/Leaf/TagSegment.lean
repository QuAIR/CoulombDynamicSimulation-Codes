module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.TagCounted
public import CoulombDynamics.Leaf.Stream.Segment
public import CoulombDynamics.Leaf.LabelRecovered

/-!
# Tagged sources for rejection, reflections and the inverse call
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Layout

open Execution Workspace

set_option synthInstance.maxSize 2048

open Function.Embedding

variable {D A : Type} [Fintype D] [Address D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
    {b n r d t : ℕ} {Q : Code (Query.Cell D A b)}

def selectTag (x : TagWalk n r d t Q) (ht : 1 ≤ t) (p c : ℕ) :
    TagWalk n ((p+1)*positionGates (Fintype.card (Fin b ⊕ A)) p b (r+50)
      + (2*rejectCost p c+5)+3) (d+5+(p+1)*2) (t+1) (selected Q p c).code := by
  let y := TagWalk.leaf n (show (rejection D (Fin b ⊕ A) p b c).code.length ≤ _
    from gates_rejection (D:=D) (S:=Fin b ⊕ A) p b c)
    ((rejection_labelled D (Fin b ⊕ A) p b c).mono (Nat.succ_pos t))
  refine ((y.embed (Exact.spread _ inr)).append
    ((allTag x ht c p).embed (Exact.spread _ inl))).mono le_rfl ?_ (by omega)
  have := Nat.mul_le_mul_left (p+1) (positionWork_le (Fintype.card (Fin b ⊕ A)) p b r)
  omega

def unitTag (x : TagWalk n r d t Q) (ht : 1 ≤ t) (p c : ℕ) :
    TagWalk n (unitGates (Fintype.card (Fin b ⊕ A)) p b c (r+50)+7)
      (d+7+(p+1)*2) (t+1) (unit p c Q).code := by
  let y := TagWalk.leaf n (show (uniform D (Fin b ⊕ A) p b c).code.length ≤ _
    from (gates_uniform _ _ _ _ _).le)
    ((uniform_labelled D (Fin b ⊕ A) p b c).mono (Nat.succ_pos t))
  let z := ((selectTag x ht p c).embed (Exact.spread _ inr)).append
    (y.adjoint.embed (Exact.spread _ inl))
  refine ((y.embed (Exact.spread _ inr)).append (z.embed (Exact.spread _ inl))).mono
    le_rfl ?_ (by omega)
  unfold unitGates
  omega

def recoverTag (x : TagWalk n r d t Q) (ht : 1 ≤ t) (p c : ℕ) :
    TagWalk n (segmentGates (b+Fintype.card A) p b c (r+50)+50)
      (d+2*p+20) (t+1) (recovered Q p c).code := by
  let u := unitTag x ht p c
  let v := TagWalk.leaf n (show (negative D (Fin b ⊕ A) p b c).code.length ≤ _
    from (gates_negative _ _ _ _ _).le)
    ((negative_labelled D (Fin b ⊕ A) p b c).mono (Nat.succ_pos t))
  let w := TagWalk.leaf n (show (positive D (Fin b ⊕ A) p b c).code.length ≤ _
    from (gates_positive _ _ _ _ _).le)
    ((positive_labelled D (Fin b ⊕ A) p b c).mono (Nat.succ_pos t))
  refine ((u.embed (Exact.spread _ inr)).append
    (((w.embed (Exact.spread _ inr)).append
      (((u.adjoint.embed (Exact.spread _ inr)).append
        (((v.embed (Exact.spread _ inr)).append
          (u.embed (Exact.spread _ inl))).embed (Exact.spread _ inl))).embed
            (Exact.spread _ inl))).embed (Exact.spread _ inl))).mono le_rfl ?_ (by omega)
  have he := extra_le (Fin b ⊕ A) p b c
  simp only [Fintype.card_sum, Fintype.card_fin] at he
  simp only [segmentGates,Fintype.card_sum,Fintype.card_fin]
  omega

end CoulombDynamics.Leaf.Layout
