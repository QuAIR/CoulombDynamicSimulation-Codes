module

public import CoulombDynamics.Uniform.Rotation.Twist

/-!
# Controlled rotations and their physical gate errors
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open scoped Matrix.Norms.L2Operator

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def restrict (e : α ≃ β) : Matrix β β ℂ →⋆ₙₐ[ℂ] Matrix α α ℂ where
  toFun A := A.submatrix e e
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := (submatrix_mul_equiv _ _ _ _ _).symm
  map_star' _ := rfl

theorem restrict_error (e : α ≃ β) (A B : Matrix β β ℂ) :
    ‖A.submatrix e e - B.submatrix e e‖ ≤ ‖A-B‖ := by
  have h := NonUnitalStarAlgHom.norm_apply_le (restrict e) (A-B)
  rw [map_sub] at h
  exact h

def onBit (b : Bit) : QubitOp →⋆ₙₐ[ℂ] Matrix (Bit × Bit) (Bit × Bit) ℂ where
  toFun A := blockDiagonal fun i => if i = b then A else 0
  map_zero' := by ext; simp [blockDiagonal_apply]
  map_add' := by
    intro A B
    rw [← blockDiagonal_add]
    congr 1
    funext i
    by_cases h : i = b <;> simp [h]
  map_smul' := by
    intro r A
    ext i j
    by_cases h : i.2 = b <;> simp [blockDiagonal_apply,h]
  map_mul' := by
    intro A B
    rw [← blockDiagonal_mul]
    congr 1
    funext i
    by_cases h : i = b <;> simp [h]
  map_star' := by
    intro A
    simp only [star_eq_conjTranspose,blockDiagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : i = b <;> simp [h]

theorem conditional_error (b : Bit) (A B : QubitOp) :
    ‖blockDiagonal (whenBit b A) - blockDiagonal (whenBit b B)‖ ≤ ‖A-B‖ := by
  have he : blockDiagonal (whenBit b A) - blockDiagonal (whenBit b B) =
      onBit b (A-B) := by
    rw [← blockDiagonal_sub]
    change blockDiagonal (whenBit b A - whenBit b B) = blockDiagonal
      (fun i => if i = b then A-B else 0)
    congr 1
    funext i
    by_cases h : i = b <;> simp [whenBit,h]
  rw [he]
  exact NonUnitalStarAlgHom.norm_apply_le _ _

def single (a : Pulse) : Operator (Fin 1) := (unaryToken a).matrix

def pair (s : Bit) (a : Pulse) : Operator (Fin 2) := (binaryToken s a).matrix

theorem unary_error (a b : Pulse) :
    ‖single a - single b‖ ≤ discrepancy a b :=
  (restrict_error (Equiv.funUnique (Fin 1) Bit) _ _).trans (matrix_error a b)

theorem binary_error (s : Bit) (a b : Pulse) :
    ‖pair s a - pair s b‖ ≤ discrepancy a b :=
  (restrict_error (finTwoArrowEquiv Bit) _ _).trans
    ((conditional_error s _ _).trans (matrix_error a b))

end CoulombDynamics.Uniform.Rotation
