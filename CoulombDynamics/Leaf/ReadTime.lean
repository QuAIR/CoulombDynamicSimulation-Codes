module

public import CoulombDynamics.Leaf.Scatter
public import CoulombDynamics.Workspace.Enable
public import CoulombDynamics.Workspace.Sampling.Step

/-!
# Read-only time controls for a full unitary call

The time word is copied into a dedicated signal field by XOR. The
underlying circuit can act arbitrarily on that copy, even on nonzero
signal inputs. The outer time register is a control for every column.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace Function.Embedding

variable {D A W : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype W] [DecidableEq W]

theorem surround (p q : Code W) {x y u v : Bits W}
    (hx : Sends (Code.compile p) x u) (hy : Sends (Code.compile p) y v) :
    Code.eval (p ++ q ++ Code.inverse p) x y = Code.eval q u v := by
  have hp (i : Bits W) : Code.eval p i x = if i = u then 1 else 0 := by
    have h := congrFun hx i
    rwa [mulVec_ket, ket_apply] at h
  have hr (i : Bits W) : Code.eval p i y = if i = v then 1 else 0 := by
    have h := congrFun hy i
    rwa [mulVec_ket, ket_apply] at h
  simp [Code.eval_append, Matrix.mul_apply, Matrix.conjTranspose_apply, hp, hr]

namespace Query

abbrev Cell (D A : Type) (b : ℕ) := D ⊕ Fin b ⊕ A

variable {b : ℕ}

def timeWires (D A : Type) (b : ℕ) : (Fin b ⊕ Fin b ⊕ A) ↪ (Fin b ⊕ Cell D A b) :=
  sumMap (Function.Embedding.refl _) inr

def copy (D A : Type) (b : ℕ) : Code (Fin b ⊕ Cell D A b) :=
  Code.onWires (timeWires D A b) (load (fun i => Source.wire i))

def toggle (t : Workspace.Word b) (x : Bits (Cell D A b)) : Bits (Cell D A b) :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (fun i => x (.inr (.inl i)) + t i)
    (fun a => x (.inr (.inr a))))

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
theorem toggle_twice (t : Workspace.Word b) (x : Bits (Cell D A b)) :
    toggle t (toggle t x) = x := by
  funext j
  rcases j with d|i|a
  · rfl
  · exact bit_involution _ _
  · rfl

def shift (D A : Type) (t : Workspace.Word b) : Equiv.Perm (Bits (Cell D A b)) :=
  ⟨toggle t, toggle t, toggle_twice t, toggle_twice t⟩

theorem copy_sends (t : Workspace.Word b) (x : Bits (Cell D A b)) :
    Sends (Code.compile (copy D A b)) (Sum.elim t x) (Sum.elim t (toggle t x)) := by
  rw [copy, Code.compile_onWires]
  apply Sends.onWires
  · have h := load_sends (fun i => Source.wire i) t (fun i => x (.inr (.inl i)))
      (fun a : A => x (.inr (.inr a)))
    convert h using 1 <;> funext i <;> rcases i with j|k|a <;> rfl
  · rw [rest_eq_iff]
    rintro (j|d|a) h
    · rfl
    · rfl
    · exact False.elim (h ⟨.inr a,rfl⟩)

def timed (p : Code (Cell D A b)) : Code (Fin b ⊕ Cell D A b) :=
  copy D A b ++ Code.onWires inr p ++ Code.inverse (copy D A b)

def atWord (p : Code (Cell D A b)) (t : Workspace.Word b) : Operator (Cell D A b) :=
  (Code.eval p).submatrix (shift D A t) (shift D A t)

theorem timed_entry (p : Code (Cell D A b)) (t u : Workspace.Word b)
    (x y : Bits (Cell D A b)) :
    Code.eval (timed p) (Sum.elim t x) (Sum.elim u y) =
      if t = u then atWord p t x y else 0 := by
  classical
  rw [timed, surround _ _ (copy_sends _ _) (copy_sends _ _), Code.eval_onWires,
    place_apply]
  simp only [rest_right]
  change Code.eval p (toggle t x) (toggle u y) * (if t = u then 1 else 0) = _
  by_cases he : t = u
  · subst u
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
    rfl
  · rw [ite_eq_right he, ite_eq_right he, mul_zero]

theorem atWord_unitary (p : Code (Cell D A b)) (t : Workspace.Word b) :
    (atWord p t)ᴴ * atWord p t = 1 := by
  rw [atWord, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    show (Code.eval p)ᴴ * Code.eval p = 1 from (Code.unitary p).1, Matrix.submatrix_one_equiv]

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
@[simp] theorem timed_length (p : Code (Cell D A b)) :
    (timed p).length = p.length + 2*b := by
  simp [timed, copy]
  omega

end Query
end CoulombDynamics.Leaf
