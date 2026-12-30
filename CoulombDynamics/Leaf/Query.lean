module

public import CoulombDynamics.Leaf.ReadTime

/-!
# Enabling a time call from the sorted coins

One more controlled bit suppresses the padded calls. The output time
and activation words are coherent controls, so the address network
can be reversed immediately after each step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace

namespace Query

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  {b : ℕ} (p : Code (Cell D A b))

def active (u : Bits (Unit ⊕ Fin b)) : Operator (Cell D A b) :=
  if u (.inl ()) = 1 then atWord p (u ∘ Sum.inr) else 1

def controlled : Code ((Unit ⊕ Fin b) ⊕ Cell D A b) :=
  Code.onWires (Equiv.sumAssoc Unit (Fin b) (Cell D A b)).symm.toEmbedding
    (Network.byBit 1 (timed p))

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
theorem length_controlled : (controlled p).length ≤ 5 * (p.length + 2*b) := by
  rw [controlled, Code.length_onWires, ← timed_length]
  exact Network.length_byBit _ _

theorem eval_active (a : Bits Unit) (t : Workspace.Word b) (x : Bits (Cell D A b)) :
    Code.eval (Network.byBit 1 (timed p)) *ᵥ ket (triple a t x) =
      ∑ y, active p (Sum.elim a t) y x • ket (triple a t y) := by
  rw [triple, Network.eval_byBit]
  by_cases h : a () = 1
  · rw [ite_eq_left h, sum_pair]
    simp only [active, Sum.elim_inl, h, ite_true, timed_entry, ite_smul, zero_smul,
      ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ]
    rfl
  · simp [active, h, triple, Matrix.one_apply]

theorem eval_controlled (u : Bits (Unit ⊕ Fin b)) (x : Bits (Cell D A b)) :
    Code.eval (controlled p) *ᵥ ket (Sum.elim u x) =
      ∑ y, active p u y x • ket (Sum.elim u y) := by
  unfold controlled
  apply Code.onWires_column
  · have he (z : Bits (Cell D A b)) :
        Sum.elim u z ∘ (Equiv.sumAssoc Unit (Fin b) (Cell D A b)).symm.toEmbedding =
        triple (u ∘ Sum.inl) (u ∘ Sum.inr) z := by
      funext j
      rcases j with _|_|_ <;> rfl
    simp only [he]
    have hv := eval_active p (u ∘ Sum.inl) (u ∘ Sum.inr) x
    have hu : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by
      funext j
      cases j <;> rfl
    rwa [hu] at hv
  · intro z
    rw [rest_eq_iff]
    exact fun i hi => False.elim (hi ((Equiv.sumAssoc Unit (Fin b) (Cell D A b)).symm.surjective i))

abbrev Base (D A : Type) (b : ℕ) := Bits D × Bits (Fin b ⊕ A)

def call (i : ℕ) : Counter.Call (Bits D) (Bits (Fin b ⊕ A)) :=
  (atWord p (digits b i)).submatrix (splitBits D (Fin b ⊕ A)).symm (splitBits D (Fin b ⊕ A)).symm

theorem call_unitary (i : ℕ) : (call p i)ᴴ * call p i = 1 := by
  rw [call, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, atWord_unitary,
    Matrix.submatrix_one_equiv]

def chosen (u : Bits (Unit ⊕ Fin b)) : Counter.Call (Bits D) (Bits (Fin b ⊕ A)) :=
  if u (.inl ()) = 1 then call p (value (u ∘ Sum.inr)) else 1

theorem chosen_entry (u : Bits (Unit ⊕ Fin b)) (x y : Base D A b) :
    active p u ((splitBits D (Fin b ⊕ A)).symm x) ((splitBits D (Fin b ⊕ A)).symm y) =
      chosen p u x y := by
  unfold active chosen
  split
  · rw [call, digits_value]
    rfl
  · simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq]

end Query
end CoulombDynamics.Leaf
