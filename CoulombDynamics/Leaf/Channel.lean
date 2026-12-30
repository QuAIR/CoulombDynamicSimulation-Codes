module

public import CoulombDynamics.Leaf.Combination

/-!
# Bidirectional enumeration of matrix entries

An address is drawn uniformly. A nonzero branch maps one input and its
address to one output and its reverse address. The partial inverse makes
all successful branches distinguishable in either direction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

/-- A weighted partial permutation on data and a finite address space.
The values of the two address maps on zero-weight branches are immaterial. -/
structure Channel (ι α : Type*) where
  forward : ι × α → ι × α
  backward : ι × α → ι × α
  amp : ι × α → ℂ
  inverse : ∀ x, amp x ≠ 0 → backward (forward x) = x
  bound : ∀ x, ‖amp x‖ ≤ 1

namespace Channel

variable {ι α : Type*} (K : Channel ι α)

theorem injective_on {x y : ι × α} (hx : K.amp x ≠ 0) (hy : K.amp y ≠ 0)
    (he : K.forward x = K.forward y) : x = y := by
  rw [← K.inverse x hx, he, K.inverse y hy]

def zero (ι α : Type*) : Channel ι α where
  forward := id
  backward := id
  amp _ := 0
  inverse _ _ := rfl
  bound _ := by simp

def identity (ι α : Type*) : Channel ι α where
  forward := id
  backward := id
  amp _ := 1
  inverse _ _ := rfl
  bound _ := norm_one.le

variable [DecidableEq ι] [DecidableEq α]

def core : Matrix (ι × α) (ι × α) ℂ :=
  Matrix.of fun y x => if K.forward x = y then K.amp x else 0

@[simp] theorem core_apply (y x : ι × α) :
    K.core y x = if K.forward x = y then K.amp x else 0 := rfl

theorem core_backward (y x : ι × α) (hne : K.backward y ≠ x) : K.core y x = 0 := by
  rw [core_apply]
  split
  next h =>
    by_contra he
    exact hne (h ▸ K.inverse x he)
  · rfl

variable [Fintype α]

omit [DecidableEq α] in
def raw : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∑ a, if (K.forward (j,a)).1 = i then K.amp (j,a) else 0

omit [DecidableEq α] in
def matrix : Matrix ι ι ℂ := (Fintype.card α : ℝ)⁻¹ • K.raw

omit [DecidableEq α] in
@[simp] theorem raw_apply (i j : ι) :
    K.raw i j = ∑ a, if (K.forward (j,a)).1 = i then K.amp (j,a) else 0 := rfl

theorem sum_core (i j : ι) : (∑ a, ∑ b, K.core (i,b) (j,a)) = K.raw i j := by
  rw [raw_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [core_apply, Prod.ext_iff, ite_and]
  by_cases h : (K.forward (j,a)).1 = i <;> simp [h]

omit [DecidableEq α] in
@[simp] theorem matrix_zero (ι α : Type*) [Fintype α] [DecidableEq ι] :
    (zero ι α).matrix = 0 := by
  ext i j
  simp [matrix, zero]

omit [DecidableEq α] in
@[simp] theorem matrix_identity (ι α : Type*) [Fintype α] [Nonempty α] [DecidableEq ι] :
    (identity ι α).matrix = 1 := by
  ext i j
  simp only [matrix, Matrix.smul_apply, raw_apply, identity, id_eq, Matrix.one_apply,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (show (Fintype.card α : ℝ) ≠ 0 by positivity)]
  simp only [eq_comm]

variable [Fintype ι]

theorem core_bound {u : ℝ} (h : ∀ x, ‖K.amp x‖ ≤ u) (hu : 0 ≤ u) : EntryBound K.core u := by
  refine ⟨hu, ?_, ?_⟩
  · intro y
    rw [Finset.sum_eq_single (K.backward y)]
    · rw [core_apply]
      split
      · exact h _
      · simpa using hu
    · exact fun x _ he => by rw [K.core_backward y x he.symm, norm_zero]
    · simp
  · intro x
    simp only [core_apply, apply_ite norm, norm_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact h _

theorem matrix_bound {u : ℝ} (h : ∀ x, ‖K.amp x‖ ≤ u) (hu : 0 ≤ u) :
    EntryBound K.matrix u := by
  have hc := K.core_bound h hu
  have hv : EntryBound K.raw (Fintype.card α * u) := by
    refine ⟨by positivity, ?_, ?_⟩
    · intro i
      calc
        _ ≤ ∑ j, ∑ a, ∑ b, ‖K.core (i,b) (j,a)‖ := by
          apply Finset.sum_le_sum
          intro j _
          rw [← sum_core]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
        _ = ∑ b, ∑ x, ‖K.core (i,b) x‖ := by
          simp only [Fintype.sum_prod_type]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset α))
            (t := (Finset.univ : Finset α)) (f := fun a b => ‖K.core (i,b) (_,a)‖)]
          rw [Finset.sum_comm]
        _ ≤ _ := by
          simpa using Finset.sum_le_sum (s := Finset.univ) (fun b _ => hc.row (i,b))
    · intro j
      calc
        _ ≤ ∑ i, ∑ a, ∑ b, ‖K.core (i,b) (j,a)‖ := by
          apply Finset.sum_le_sum
          intro i _
          rw [← sum_core]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
        _ = ∑ a, ∑ y, ‖K.core y (j,a)‖ := by
          rw [Finset.sum_comm]
          simp only [Fintype.sum_prod_type]
        _ ≤ _ := by
          simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => hc.col (j,a))
  apply (hv.smul_real (b := (Fintype.card α : ℝ)⁻¹) (by positivity)).mono
  rcases isEmpty_or_nonempty α with hα | hα
  · simpa using hu
  · rw [inv_mul_cancel_left₀ (by positivity)]

theorem norm_le : ‖K.matrix‖ ≤ 1 := (K.matrix_bound K.bound zero_le_one).opNorm

end Channel
end CoulombDynamics.Leaf
