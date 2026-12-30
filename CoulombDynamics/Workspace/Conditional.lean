module

public import CoulombDynamics.Workspace.Logic
public import CoulombDynamics.Execution.Columns

/-!
# Coherent action controlled by a computed word

The action may mix every state of the target. Each column preserves the
computed word so that the exact reverse pass erases all auxiliary bits.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution Function.Embedding Borrow Matrix

variable {I O D A : Type}

def judge : (I ⊕ O ⊕ A) ↪ (I ⊕ D) ⊕ O ⊕ A :=
  sumMap inl (Function.Embedding.refl _)

def applyTo : (O ⊕ D) ↪ (I ⊕ D) ⊕ O ⊕ A where
  toFun
    | .inl o => .inr (.inl o)
    | .inr d => .inl (.inr d)
  inj' := by rintro (o|d) (o'|d') h <;> simp_all

variable [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype D] [DecidableEq D]

def conditional (p : Network I O) (q : Code (O ⊕ D)) : Code ((I ⊕ D) ⊕ O ⊕ p.Mem) :=
  Code.onWires judge p.body ++ Code.onWires applyTo q ++ Code.inverse (Code.onWires judge p.body)

omit [Fintype D] [DecidableEq D] in
@[simp] theorem length_conditional (p : Network I O) (q : Code (O ⊕ D)) :
    (p.conditional q).length = 2*p.cost + q.length := by
  simp only [conditional,List.length_append,Code.length_onWires,Code.length_inverse,cost]
  omega

theorem eval_conditional (p : Network I O) (q : Code (O ⊕ D)) (x : Bits I) (y : Bits D)
    (a : Bits D → ℂ)
    (hq : Code.eval q *ᵥ ket (Sum.elim (p.run x) y) =
      ∑ z, a z • ket (Sum.elim (p.run x) z)) :
    Code.eval (p.conditional q) *ᵥ ket (Sum.elim (Sum.elim x y) 0) =
      ∑ z, a z • ket (Sum.elim (Sum.elim x z) 0) := by
  obtain ⟨g,hg⟩ := p.correct x
  let w (z : Bits D) : Bits ((I ⊕ D) ⊕ O ⊕ p.Mem) :=
    Sum.elim (Sum.elim x z) (Sum.elim (p.run x) g)
  have pass (z : Bits D) : Moves (Code.onWires judge p.body)
      (Sum.elim (Sum.elim x z) 0) (w z) := by
    apply Moves.onWires
    · unfold Moves
      convert hg using 1
      · funext i; rcases i with i|o|a <;> rfl
      · funext i; rcases i with i|o|a <;> rfl
    · rw [rest_eq_iff]
      rintro ((i|d)|o|a) h
      · rfl
      · rfl
      · exact False.elim (h ⟨.inr (.inl o),rfl⟩)
      · exact False.elim (h ⟨.inr (.inr a),rfl⟩)
  have middle : Code.eval (Code.onWires applyTo q) *ᵥ ket (w y) =
      ∑ z, a z • ket (w z) := by
    apply Code.onWires_column
    · have he (z : Bits D) : w z ∘ applyTo = Sum.elim (p.run x) z := by
        funext i
        rcases i with o|d <;> rfl
      simp only [he]
      exact hq
    · intro z
      rw [rest_eq_iff]
      rintro ((i|d)|o|a) h
      · rfl
      · exact False.elim (h ⟨.inr d,rfl⟩)
      · rfl
      · rfl
  have first : Code.eval (Code.onWires judge p.body) *ᵥ ket (Sum.elim (Sum.elim x y) 0) = ket (w y) :=
    pass y
  rw [conditional,Code.eval_append,Code.eval_append,← mulVec_mulVec,← mulVec_mulVec,
    first,middle,Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mulVec_smul]
  exact congrArg (fun v : Bits ((I ⊕ D) ⊕ O ⊕ p.Mem) → ℂ => a z • v) (pass z).inverse

end CoulombDynamics.Workspace.Network
