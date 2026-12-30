module

public import CoulombDynamics.Leaf.Physical

/-!
# Extension beyond legal record encodings

Only compressed generator blocks have to preserve the encoded space
in both directions. The full unitary, its garbage branches, and the
unused bit patterns can otherwise be arbitrary. This permits a simple
zero-signal reflection even on registers with unused states.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Execution

structure Reduces {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : Matrix κ ι ℂ) (X : Matrix κ κ ℂ) (Y : Matrix ι ι ℂ) : Prop where
  right : X * E = E * Y
  left : Eᴴ * X = Y * Eᴴ

namespace Reduces

variable {ι κ α : Type*} [Fintype ι] [Fintype κ]
  {E : Matrix κ ι ℂ} {X Z : Matrix κ κ ℂ} {Y U : Matrix ι ι ℂ}

theorem adjoint (h : Reduces E X Y) : Reduces E Xᴴ Yᴴ := by
  constructor
  · simpa using congrArg Matrix.conjTranspose h.left
  · simpa using congrArg Matrix.conjTranspose h.right

theorem mul (h : Reduces E X Y) (g : Reduces E Z U) : Reduces E (X*Z) (Y*U) := by
  constructor
  · rw [Matrix.mul_assoc, g.right, ← Matrix.mul_assoc, h.right, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, h.left, Matrix.mul_assoc, g.left, Matrix.mul_assoc]

theorem smul (h : Reduces E X Y) (r : ℝ) : Reduces E (r • X) (r • Y) := by
  constructor
  · rw [Matrix.smul_mul, h.right, Matrix.mul_smul]
  · rw [Matrix.mul_smul, h.left, Matrix.smul_mul]

theorem sum {X : α → Matrix κ κ ℂ} {Y : α → Matrix ι ι ℂ}
    (s : Finset α) (h : ∀ i, Reduces E (X i) (Y i)) :
    Reduces E (∑ i ∈ s, X i) (∑ i ∈ s, Y i) := by
  constructor
  · rw [Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => (h i).right)
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => (h i).left)

theorem mean [Fintype α] {X : α → Matrix κ κ ℂ} {Y : α → Matrix ι ι ℂ}
    (h : ∀ i, Reduces E (X i) (Y i)) :
    Reduces E (average X) (average Y) :=
  (sum Finset.univ h).smul _

variable [DecidableEq ι] [DecidableEq κ]

theorem one (E : Matrix κ ι ℂ) : Reduces E 1 1 := by constructor <;> simp

omit [DecidableEq κ] in
theorem compress (h : Reduces E X Y) (he : Eᴴ * E = 1) : Eᴴ * X * E = Y := by
  rw [Matrix.mul_assoc, h.right, ← Matrix.mul_assoc, he, Matrix.one_mul]

theorem prod {X : α → Matrix κ κ ℂ} {Y : α → Matrix ι ι ℂ}
    (h : ∀ i, Reduces E (X i) (Y i)) (xs : List α) :
    Reduces E (xs.map X).prod (xs.map Y).prod := by
  induction xs with
  | nil => exact one E
  | cons i xs ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact (h i).mul ih

theorem approximation {X : ℕ → Matrix κ κ ℂ} {Y : ℕ → Matrix ι ι ℂ}
    (h : ∀ i, Reduces E (X i) (Y i)) (A T : ℝ) (N r p : ℕ) :
    Reduces E (Grid.approximation X A T N r p) (Grid.approximation Y A T N r p) := by
  unfold Grid.approximation
  apply sum
  intro j
  apply smul
  unfold Grid.meanWord
  apply mean
  intro u
  exact prod h _

end Reduces
end CoulombDynamics.Leaf
