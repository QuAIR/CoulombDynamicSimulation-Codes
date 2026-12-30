module

public import CoulombDynamics.Leaf.PathPrepare
public import Mathlib.Data.Matrix.Block

/-!
# Unitary completion of the two path preparations

Each isometry is completed by a Hermitian involution. The original
input occupies the right summand. Its compressed transition is the
overlap of the two prepared states, including any phases.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator
open CoulombDynamics.Execution

namespace Channel

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype β]

def completion (U : Matrix β ι ℂ) : Matrix (β ⊕ ι) (β ⊕ ι) ℂ :=
  fromBlocks (1 - U * Uᴴ) U Uᴴ 0

omit [DecidableEq ι] [Fintype β] in
theorem completion_adjoint (U : Matrix β ι ℂ) : (completion U)ᴴ = completion U := by
  rw [completion,fromBlocks_conjTranspose,conjTranspose_sub,conjTranspose_mul,
    conjTranspose_conjTranspose,conjTranspose_one,conjTranspose_zero]

theorem completion_unitary (U : Matrix β ι ℂ) (hu : Uᴴ * U = 1) :
    (completion U)ᴴ * completion U = 1 := by
  have hl : (1 - U * Uᴴ) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,hu,Matrix.mul_one,sub_self]
  have hr : Uᴴ * (1 - U * Uᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hu, Matrix.one_mul, sub_self]
  rw [completion_adjoint,completion,fromBlocks_multiply,hl,hr,hu,
    Matrix.mul_sub, ← Matrix.mul_assoc (1-U*Uᴴ), hl]
  simp [fromBlocks_one]

def base (ι β : Type*) [DecidableEq ι] [DecidableEq β] :
    Matrix (β ⊕ ι) ι ℂ := encode Function.Embedding.inr

theorem completion_overlap (R F : Matrix β ι ℂ) :
    (base ι β)ᴴ * ((completion R)ᴴ * completion F) * base ι β = Rᴴ * F := by
  ext i j
  rw [base,compression_apply,completion_adjoint,completion,completion,fromBlocks_multiply]
  simp

variable {α : Type*} [DecidableEq α] [Fintype α] (K : Channel ι α)

abbrev Register (ι α : Type*) := Labels ι α ⊕ ι

def overlap : Matrix (Register ι α) (Register ι α) ℂ :=
  (completion K.prepareReverse)ᴴ * completion K.prepareForward

theorem overlap_unitary [Nonempty α] : K.overlapᴴ * K.overlap = 1 := by
  have hr := completion_unitary _ K.prepare_reverse
  have hf := completion_unitary _ K.prepare_forward
  rw [overlap,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (completion K.prepareReverse), mul_eq_one_comm.mp hr,
    Matrix.one_mul,hf]

theorem overlap_block :
    (base ι (Labels ι α))ᴴ * K.overlap * base ι (Labels ι α) = K.matrix :=
  (completion_overlap _ _).trans K.matching_preparations

end Channel

theorem Scaled.unitary_block {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Nonempty α] {a : ℝ} {X : Matrix ι ι ℂ}
    (B : Scaled ι α a X) :
    let E := Channel.base ι (Channel.Labels ι α)
    B.path.overlapᴴ * B.path.overlap = 1 ∧
    a • (Eᴴ * B.path.overlap * E) = X :=
  ⟨B.path.overlap_unitary,by rw [B.path.overlap_block,B.eval]⟩

/-- A compression with one standard data summand for every address type. -/
def UnitaryPath (α : Type*) [Fintype α] [DecidableEq α] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ℝ) (X : Matrix ι ι ℂ) : Prop :=
  let E := Channel.base ι (Channel.Labels ι α)
  Eᴴ * E = 1 ∧ ∃ U : Matrix (Channel.Register ι α) (Channel.Register ι α) ℂ,
    Uᴴ * U = 1 ∧ a • (Eᴴ * U * E) = X

theorem Scaled.unitary_path {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Nonempty α] {a : ℝ} {X : Matrix ι ι ℂ}
    (B : Scaled ι α a X) : UnitaryPath α a X :=
  ⟨Execution.encode_isometry _,B.path.overlap,B.unitary_block⟩

end CoulombDynamics.Leaf
