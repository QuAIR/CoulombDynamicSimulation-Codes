module

public import CoulombDynamics.Partition.BankError
public import CoulombDynamics.Partition.Leaves

/-!
# The small and large factors of a packed layout
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Layout

open Execution ColorWord Matrix
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {n m g N S Q w : ℕ} {J V σ : Type} (A : Layout N S J V) (D : System n m g N w σ V)

def heads : J ↪ Fin S := ⟨A.cells.head,A.cells.head_injective⟩

def smallPart (Q : ℕ) (T : ℝ) (j : J) : Matrix (D.Data (A.span j)) (D.Data (A.span j)) ℂ :=
  if (A.span j).internal N Q then 1 else D.target (A.span j) T

def largePart (Q : ℕ) (T : ℝ) (j : J) : Matrix (D.Data (A.span j)) (D.Data (A.span j)) ℂ :=
  if (A.span j).internal N Q then D.target (A.span j) T else 1

theorem small_unitary (Q : ℕ) (T : ℝ) (j : J) :
    A.smallPart D Q T j ∈ unitaryGroup _ ℂ := by
  rw [smallPart]
  split
  · exact one_mem _
  exact D.target_unitary _ _

theorem large_unitary (Q : ℕ) (T : ℝ) (j : J) :
    A.largePart D Q T j ∈ unitaryGroup _ ℂ := by
  rw [largePart]
  split
  · exact D.target_unitary _ _
  exact one_mem _

variable [Fintype J]

def smallTarget (Q : ℕ) (T : ℝ) := Independent.product (A.smallPart D Q T)
def largeTarget (Q : ℕ) (T : ℝ) := Independent.product (A.largePart D Q T)

theorem target_eq (Q : ℕ) (T : ℝ) :
    A.target D T = A.largeTarget D Q T * A.smallTarget D Q T := by
  rw [largeTarget,smallTarget,Independent.mul]
  ext x y
  rw [target,Matrix.of_apply,Independent.apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [largePart,smallPart]
  split <;> simp

theorem target_unitary (T : ℝ) : A.target D T ∈ unitaryGroup _ ℂ :=
  Independent.unitary (fun j => D.target (A.span j) T) (fun j => D.target_unitary (A.span j) T)

theorem smallTarget_unitary (Q : ℕ) (T : ℝ) : A.smallTarget D Q T ∈ unitaryGroup _ ℂ :=
  Independent.unitary _ (A.small_unitary D Q T)

theorem largeTarget_unitary (Q : ℕ) (T : ℝ) : A.largeTarget D Q T ∈ unitaryGroup _ ℂ :=
  Independent.unitary _ (A.large_unitary D Q T)

end CoulombDynamics.Partition.Window.Layout
