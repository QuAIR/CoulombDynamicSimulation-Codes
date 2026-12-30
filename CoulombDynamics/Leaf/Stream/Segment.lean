module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Stream.Counted

/-!
# Streaming all branches, the two reflections and the inverse call
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Leaf.Layout

open Execution Workspace

set_option synthInstance.maxSize 2048

open Function.Embedding

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
    {b n r d : ℕ} {Q : Code (Query.Cell D A b)}

theorem positionWork_le (s p b r : ℕ) :
    positionWork s p b r ≤ positionGates s p b (r+50) := by
  unfold positionWork Query.stepWork positionGates Query.stepBound
  omega

def selectWalk (x : Uniform.Walk n r d Q) (p c : ℕ) :
    Uniform.Walk n ((p+1)*positionGates (Fintype.card (Fin b ⊕ A)) p b (r+50)
      + (2*rejectCost p c+5)+3) (d+5+(p+1)*2) (selected Q p c).code := by
  let y := Uniform.Walk.leaf n (show (rejection D (Fin b ⊕ A) p b c).code.length ≤ _
    from gates_rejection (D:=D) (S:=Fin b ⊕ A) p b c)
  refine ((y.embed (Exact.spread _ inr)).append
    ((allWalk x c p).embed (Exact.spread _ inl))).mono le_rfl ?_ (by omega)
  have := Nat.mul_le_mul_left (p+1) (positionWork_le (Fintype.card (Fin b ⊕ A)) p b r)
  omega

def unitWalk (x : Uniform.Walk n r d Q) (p c : ℕ) :
    Uniform.Walk n (unitGates (Fintype.card (Fin b ⊕ A)) p b c (r+50)+7)
      (d+7+(p+1)*2) (unit p c Q).code := by
  let y := Uniform.Walk.leaf n (show (uniform D (Fin b ⊕ A) p b c).code.length ≤ _
    from (gates_uniform _ _ _ _ _).le)
  let z := ((selectWalk x p c).embed (Exact.spread _ inr)).append
    (y.adjoint.embed (Exact.spread _ inl))
  refine ((y.embed (Exact.spread _ inr)).append (z.embed (Exact.spread _ inl))).mono
    le_rfl ?_ (by omega)
  unfold unitGates
  omega

def recoverWalk (x : Uniform.Walk n r d Q) (p c : ℕ) :
    Uniform.Walk n (segmentGates (b+Fintype.card A) p b c (r+50)+50)
      (d+2*p+20) (recovered Q p c).code := by
  let u := unitWalk x p c
  let v := Uniform.Walk.leaf n (show (negative D (Fin b ⊕ A) p b c).code.length ≤ _
    from (gates_negative _ _ _ _ _).le)
  let w := Uniform.Walk.leaf n (show (positive D (Fin b ⊕ A) p b c).code.length ≤ _
    from (gates_positive _ _ _ _ _).le)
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
