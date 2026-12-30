module

public import CoulombDynamics.Workspace.Conditional

/-!
# Positive and negative control by a computed Boolean wire
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution Matrix Function.Embedding

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

theorem controlled_column (s : Bit) (A : Operator D) (b : Bits Unit) (y : Bits D) :
    controlled s A *ᵥ ket (Sum.elim y b) =
      ∑ z, (if b () = s then A else 1) z y • ket (Sum.elim z b) := by
  let B : Operator D := if b () = s then A else 1
  refine Eq.trans (b := place inl B *ᵥ ket (Sum.elim y b)) ?_ ?_
  · funext w
    rw [mulVec_ket,mulVec_ket,controlled,submatrix_apply,blockDiagonal_apply,
      place_apply]
    simp only [rest_left]
    change (if w (.inr ()) = b () then
        (if w (.inr ()) = s then A else 1) (w ∘ Sum.inl) y else 0) =
      B (w ∘ Sum.inl) y * (if w ∘ Sum.inr = b then 1 else 0)
    have he : w ∘ Sum.inr = b ↔ w (.inr ()) = b () :=
      ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
    by_cases h : w (.inr ()) = b () <;> simp [he,h,B]
  · apply place_column
    · exact sum_column B y
    · exact fun _ => (rest_left _ _).2 rfl

def byBit (s : Bit) (q : Code D) : Code (Unit ⊕ D) :=
  Code.onWires (Equiv.sumComm D Unit).toEmbedding (Code.control s q)

omit [Fintype D] [DecidableEq D] in
theorem length_byBit (s : Bit) (q : Code D) : (byBit s q).length ≤ 5*q.length := by
  rw [byBit,Code.length_onWires]
  exact Code.length_control _ _

theorem eval_byBit (s : Bit) (q : Code D) (b : Bits Unit) (y : Bits D) :
    Code.eval (byBit s q) *ᵥ ket (Sum.elim b y) =
      ∑ z, (if b () = s then Code.eval q else 1) z y • ket (Sum.elim b z) := by
  unfold byBit
  apply Code.onWires_column
  · have he (z : Bits D) :
        Sum.elim b z ∘ (Equiv.sumComm D Unit).toEmbedding = Sum.elim z b := by
      funext i; cases i <;> rfl
    simp only [he,Code.eval_control]
    exact controlled_column s _ _ _
  · intro z
    rw [rest_eq_iff]
    intro i hi
    exact False.elim (hi ((Equiv.sumComm D Unit).surjective i))

def enable (p : Network I Unit) (s : Bit) (q : Code D) :=
  p.conditional (byBit s q)

omit [Fintype D] [DecidableEq D] in
theorem length_enable (p : Network I Unit) (s : Bit) (q : Code D) :
    (p.enable s q).length ≤ 2*p.cost + 5*q.length := by
  rw [enable,length_conditional]
  exact Nat.add_le_add_left (length_byBit _ _) _

theorem eval_enable (p : Network I Unit) (s : Bit) (q : Code D) (x : Bits I) (y : Bits D) :
    Code.eval (p.enable s q) *ᵥ ket (Sum.elim (Sum.elim x y) 0) =
      ∑ z, (if p.run x () = s then Code.eval q else 1) z y • ket (Sum.elim (Sum.elim x z) 0) :=
  eval_conditional _ _ _ _ _ (eval_byBit _ _ _ _)

end CoulombDynamics.Workspace.Network
