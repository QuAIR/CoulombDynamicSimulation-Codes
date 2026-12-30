module

public import CoulombDynamics.Leaf.Exact

/-!
# Placing an exact circuit among spectators

The coordinate equivalence separates the index touched by a circuit
from arbitrary spectator data. The physical order of the bits need not
coincide with either part of this product.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution Function.Embedding

namespace Exact

variable {ι κ α : Type*} {D W A : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]
  {e : ι ↪ Bits D} {M : Matrix ι ι ℂ} {N : Matrix κ κ ℂ}

def insert (j : D ↪ W) (A : Type) : (D ⊕ A) ↪ W ⊕ A :=
  sumMap j (Function.Embedding.refl _)

omit [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] in
theorem insert_read (j : D ↪ W) (A : Type) (x : Bits W) :
    Sum.elim x (0 : Bits A) ∘ insert j A = Sum.elim (x ∘ j) 0 := by
  funext i
  cases i <;> rfl

omit [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] in
theorem insert_rest (j : D ↪ W) (A : Type) {x y : Bits W} (hr : rest j x = rest j y) :
    rest (insert j A) (Sum.elim x 0) = rest (insert j A) (Sum.elim y 0) := by
  rw [rest_eq_iff] at *
  rintro (w|a) hw
  · exact hr w (fun ⟨d,hd⟩ => hw ⟨.inl d, congrArg Sum.inl hd⟩)
  · rfl

omit [Fintype W] [DecidableEq W] [DecidableEq ι] [DecidableEq κ] in
theorem column_sum {Z : Type*} [AddCommMonoid Z] [Module ℂ Z]
    (c : κ ≃ ι × α)
    (hN : ∀ x y, N x y =
      if (c x).2 = (c y).2 then M (c x).1 (c y).1 else 0)
    (x : κ) (u : κ → Z) :
    ∑ y, N y x • u y = ∑ i, M i (c x).1 • u (c.symm (i,(c x).2)) := by
  rw [← Equiv.sum_comp c.symm (fun y => N y x • u y), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hN, Equiv.apply_symm_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

def scatter (R : Exact e M) (f : κ ↪ Bits W) (j : D ↪ W) (c : κ ≃ ι × α)
    (he : ∀ x, f x ∘ j = e (c x).1)
    (hr : ∀ x y, (c x).2 = (c y).2 → rest j (f x) = rest j (f y))
    (hN : ∀ x y, N x y =
      if (c x).2 = (c y).2 then M (c x).1 (c y).1 else 0) :
    Exact f N := by
  refine byColumns (Code.onWires (insert j R.Work) R.code) ?_
  intro x
  rw [column_sum c hN x]
  apply Code.onWires_column
  · simp only [insert_read, he, Equiv.apply_symm_apply]
    exact R.column _
  · intro i
    apply insert_rest
    exact hr _ _ (by simp)

variable (R : Exact e M) (f : κ ↪ Bits W) (j : D ↪ W) (c : κ ≃ ι × α)
  (he : ∀ x, f x ∘ j = e (c x).1)
  (hr : ∀ x y, (c x).2 = (c y).2 → rest j (f x) = rest j (f y))
  (hN : ∀ x y, N x y = if (c x).2 = (c y).2 then M (c x).1 (c y).1 else 0)

@[simp] theorem gates_scatter : (R.scatter f j c he hr hN).gates = R.gates :=
  Code.length_onWires _ _

@[simp] theorem width_scatter : (R.scatter f j c he hr hN).width = R.width := rfl

end Exact
end CoulombDynamics.Leaf
