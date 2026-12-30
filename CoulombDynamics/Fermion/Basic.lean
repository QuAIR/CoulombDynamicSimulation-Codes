module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Labelled amplitudes and one-particle actions

The record index is arbitrary, so the same definitions apply to a collection of
records after conditioning on a fixed label.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Fermion

variable {ι R : Type*} [DecidableEq R]

/-- The exchange law for fermionic amplitudes on labelled slots. -/
def Alternating (ψ : (R → ι) → ℂ) : Prop :=
  ∀ i j : R, i ≠ j → ∀ x, ψ (x ∘ Equiv.swap i j) = -ψ x

variable [Fintype ι]

/-- Action of a one-body matrix on one record, with all other records fixed. -/
def slot (i : R) (X : Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) (x : R → ι) : ℂ :=
  ∑ y, X (x i) y * ψ (Function.update x i y)

/-- Sum of the one-body observable over all records. -/
def liftOne [Fintype R] (X : Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) : (R → ι) → ℂ :=
  ∑ i, slot i X ψ

end CoulombDynamics.Fermion
