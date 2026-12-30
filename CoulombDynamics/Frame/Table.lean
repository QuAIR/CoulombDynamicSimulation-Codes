module

public import CoulombDynamics.Frame.Assignment
public import CoulombDynamics.Frame.Path

/-!
# Operations on homogeneous collision tables

A table entry keeps a complete commutator. Its adjoint parity, support
and two-sided bound are therefore retained when assignments are grouped.
The degree integration weights form averages of the tables at each step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


variable {α ι τ β : Type*} {k l : ℕ}

/-- Reassociation of degree indices does not reorder an assignment. -/
def degreeCast (h : k = l) (F : Table α ι k) : Table α ι l := h ▸ F

def averageTable (n : ℕ) (F : ℕ → Table α ι k) : Table α ι k :=
  fun w => ((n : ℝ) + 1)⁻¹ • ∑ j ∈ Finset.range (n + 1), F j w

variable [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ] [Fintype β]

/-- The complete semantics of a homogeneous expansion before support selection. -/
structure TableLaw (label : τ → α) (F : Table α (τ → β) k)
    (X : Matrix (τ → β) (τ → β) ℂ) (a : ℝ) (skew : Bool) : Prop where
  total : ∑ w, F w = X
  locality : ∀ w, OnAssignment label w (F w)
  parity : ∀ w, (F w)ᴴ = if skew then -F w else F w
  bound : ∀ w, EntryBound (F w) a

namespace TableLaw

variable {label : τ → α} {F : Table α (τ → β) k} {G : Table α (τ → β) l}
    {X Y : Matrix (τ → β) (τ → β) ℂ} {a b : ℝ} {skew : Bool}

theorem cast (h : TableLaw label F X a skew) (e : k = l) :
    TableLaw label (degreeCast e F) X a skew := by
  subst l
  exact h

theorem mono (h : TableLaw label F X a skew) (hab : a ≤ b) : TableLaw label F X b skew :=
  ⟨h.total, h.locality, h.parity, fun w => (h.bound w).mono hab⟩

theorem average {n : ℕ} {Z : ℕ → Matrix (τ → β) (τ → β) ℂ}
    {A : ℕ → Table α (τ → β) k}
    (h : ∀ j ∈ Finset.range (n + 1), TableLaw label (A j) (Z j) a false) :
    TableLaw label (averageTable n A) (((n : ℝ) + 1)⁻¹ • ∑ j ∈ Finset.range (n + 1), Z j)
      a false where
  total := by
    unfold averageTable
    rw [← Finset.smul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun j hj => (h j hj).total
  locality w := (OnAssignment.sum (fun j hj => (h j hj).locality w)).smul _
  parity w := by
    rw [averageTable, conjTranspose_smul, star_trivial, conjTranspose_sum]
    simp only [Bool.false_eq_true, ite_false]
    congr 1
    exact Finset.sum_congr rfl fun j hj => (h j hj).parity w
  bound w := by
    have h₁ : EntryBound (∑ j ∈ Finset.range (n + 1), A j w) ((Finset.range (n+1)).card * a) :=
      EntryBound.sum_const (fun j hj => (h j hj).bound w)
    apply (h₁.smul_real (show 0 ≤ ((n : ℝ) + 1)⁻¹ by positivity)).mono
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one,
      inv_mul_cancel_left₀ (show (n : ℝ) + 1 ≠ 0 by positivity)]

theorem join (h : TableLaw label F X a true) (g : TableLaw label G Y b false) :
    TableLaw label (joinTable F G) (bracket X Y) (2 * a * b) false where
  total := by rw [sum_joinTable, h.total, g.total]
  locality := by
    apply forall_append
    intro v w
    rw [joinTable_append]
    exact (h.locality v).join (g.locality w)
  parity := by
    apply forall_append
    intro v w
    rw [joinTable_append, bracket_adjoint, g.parity, h.parity]
    simp [bracket]
    abel
  bound := by
    apply forall_append
    intro v w
    rw [joinTable_append]
    exact (h.bound v).bracket (g.bound w)

end TableLaw
end CoulombDynamics.Frame
