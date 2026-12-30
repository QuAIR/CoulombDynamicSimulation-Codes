module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Checked
public import CoulombDynamics.Leaf.Tickets

/-!
# A physical call on the data and signal registers

Hadamards surround the address register alone. The flag, backward
check and phase registers are left in the signal. The two address
indices in the compressed matrix are summed independently.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution

variable {D W A S : Type} [Fintype D] [Address D] [DecidableEq D] [Fintype W] [Address W] [DecidableEq W]
  [Fintype A] [Address A] [DecidableEq A] [Fintype S] [DecidableEq S]

omit [Address W] in
theorem onEquiv (e : W ≃ S) (p : Code W) (x y : Bits S) :
    Code.eval (Code.onWires e.toEmbedding p) x y = Code.eval p (x ∘ e) (y ∘ e) := by
  classical
  have hr : rest e.toEmbedding x = rest e.toEmbedding y := by
    apply (rest_eq_iff _ _ _).mpr
    exact fun i h => False.elim (h (e.surjective i))
  rw [Code.eval_onWires, place_apply, ite_eq_left hr, mul_one]
  rfl

def asCall (p : Code (D ⊕ S)) : Counter.Call (Bits D) (Bits S) :=
  (Code.eval p).submatrix (splitBits D S).symm (splitBits D S).symm

omit [Address D] in
theorem asCall_apply (p : Code (D ⊕ S)) (x y : Bits D) (a b : Bits S) :
    asCall p (x,a) (y,b) = Code.eval p (Sum.elim x a) (Sum.elim y b) := rfl

omit [Address D] in
theorem asCall_unitary (p : Code (D ⊕ S)) : (asCall p)ᴴ * asCall p = 1 := by
  rw [asCall, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    show (Code.eval p)ᴴ * Code.eval p = 1 from (Code.unitary p).1, Matrix.submatrix_one_equiv]

def exchangeLast (D W A : Type) : ((D ⊕ W) ⊕ A) ≃ ((D ⊕ A) ⊕ W) :=
  (Equiv.sumAssoc D W A).trans ((Equiv.sumCongr (Equiv.refl D)
    (Equiv.sumComm W A)).trans (Equiv.sumAssoc D A W).symm)

def wrap (p : Code ((D ⊕ W) ⊕ A)) : Code (D ⊕ A ⊕ W) :=
  Code.onWires (Equiv.sumAssoc D A W).toEmbedding
    (sandwich (Code.onWires (exchangeLast D W A).toEmbedding p))

omit [Fintype D] [DecidableEq D] [DecidableEq W] [Fintype A] [DecidableEq A] [Address A] [Address D] in
@[simp] theorem length_wrap (p : Code ((D ⊕ W) ⊕ A)) :
    (wrap p).length = p.length + 2 * Fintype.card W := by
  simp [wrap]
  omega

omit [Address A] [Address D] in
theorem wrap_apply (p : Code ((D ⊕ W) ⊕ A)) (x y : Bits D) :
    block 0 (asCall (wrap p)) x y =
      average (fun a : Bits W => ∑ b : Bits W, Code.eval p
        (Sum.elim (Sum.elim x a) 0) (Sum.elim (Sum.elim y b) 0)) := by
  have he (z : Bits D) : Sum.elim z (0 : Bits (A ⊕ W)) ∘ (Equiv.sumAssoc D A W) =
      Sum.elim (Sum.elim z 0) 0 := by
    funext j
    rcases j with (_|_)|_ <;> rfl
  have hs (z : Bits D) (a : Bits W) :
      Sum.elim (Sum.elim z (0 : Bits A)) a ∘ exchangeLast D W A =
      Sum.elim (Sum.elim z a) 0 := by
    funext j
    rcases j with (_|_)|_ <;> rfl
  rw [block_apply, asCall_apply, wrap, onEquiv, he, he, sandwich_apply]
  apply average_congr
  intro a
  apply Finset.sum_congr rfl
  intro b _
  rw [onEquiv, hs, hs]

end CoulombDynamics.Leaf
