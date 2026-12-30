module

public import CoulombDynamics.Partition.Collect
public import CoulombDynamics.Partition.NodeBatch
public import CoulombDynamics.Partition.Compression

/-!
# A common spectator register and two changes of coordinates
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Matrix Execution Schedule
open scoped Matrix.Norms.L2Operator Kronecker Classical

variable {α β γ ι κ μ : Type} [DecidableEq γ]

def pull (e : α ≃ ι × γ) (f : β ≃ κ × γ) (M : Matrix ι κ ℂ) : Matrix α β ℂ :=
  (M ⊗ₖ (1 : Matrix γ γ ℂ)).submatrix e f

theorem pull_apply (e : α ≃ ι × γ) (f : β ≃ κ × γ)
    (M : Matrix ι κ ℂ) (x : α) (y : β) :
    pull e f M x y = M (e x).1 (f y).1 * (1 : Matrix γ γ ℂ) (e x).2 (f y).2 := rfl

theorem pull_mul [Fintype γ] [Fintype β] [Fintype κ]
    (e : α ≃ ι × γ) (f : β ≃ κ × γ) {δ : Type} (g : δ ≃ μ × γ)
    (M : Matrix ι κ ℂ) (L : Matrix κ μ ℂ) :
    pull e g (M * L) = pull e f M * pull f g L := by
  simp only [pull, submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem pull_star (e : α ≃ ι × γ) (f : β ≃ κ × γ) (M : Matrix ι κ ℂ) :
    pull f e Mᴴ = (pull e f M)ᴴ := by
  rw [pull,pull,conjTranspose_submatrix,conjTranspose_kronecker,conjTranspose_one]

theorem pull_one [DecidableEq α] [DecidableEq ι] (e : α ≃ ι × γ) :
    pull e e 1 = 1 := Subsystem.inflate_one e

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem compress_rect (A : Matrix ι κ ℂ) (e : α ↪ ι) (f : β ↪ κ) :
    (encode e)ᴴ * A * encode f = A.submatrix e f := by
  ext x y
  simp [Matrix.mul_apply]

theorem compress_rect_norm (A : Matrix ι κ ℂ) (e : α ↪ ι) (f : β ↪ κ) :
    ‖A.submatrix e f‖ ≤ ‖A‖ := by
  rw [← compress_rect]
  refine (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (isometry_norm_le _ (encode_isometry f))).trans ?_)
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact isometry_norm_le _ (encode_isometry e)

theorem pull_error (e : α ≃ ι × γ) (f : β ≃ κ × γ) (M L : Matrix ι κ ℂ) :
    ‖pull e f M - pull e f L‖ ≤
      ‖M ⊗ₖ (1 : Matrix γ γ ℂ) - L ⊗ₖ (1 : Matrix γ γ ℂ)‖ :=
  compress_rect_norm (M ⊗ₖ (1 : Matrix γ γ ℂ) - L ⊗ₖ (1 : Matrix γ γ ℂ)) e.toEmbedding f.toEmbedding

theorem bypass_all (W : Matrix κ κ ℂ) (u : κ → ℕ) (S : ℕ) (hu : ∀ i, u i ≤ S) :
    bypass W u S = W := by
  ext x y
  rw [bypass_entry,ite_eq_right (not_lt.mpr (hu y))]

theorem bypass_star (W : Matrix κ κ ℂ) (u : κ → ℕ) (S : ℕ) (hu : PreservesLoad W u) :
    bypass Wᴴ u S = (bypass W u S)ᴴ := by
  rw [bypass,bypass,conjTranspose_add,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,
    overflow_adjoint,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,hu.adjoint.commutes]

theorem batchOutput_eq (Q warm S : ℕ) [NeZero Q] (gs : List Item)
    (hu : ∀ i, (Item.assemble (amplitude Q) gs).load i ≤ S) :
    let A := Item.assemble (amplitude Q) gs
    let F := bypass A.call A.load (nextF Q warm S)
    let I := bypass A.callᴴ A.load (nextI Q warm S)
    batchOutput Q warm S gs = F * (A.beforeThird * (I * (A.afterFirst * (F * A.input)))) := by
  dsimp only
  rw [batchOutput,nextF,nextI]
  by_cases h : warm = 0
  · simp only [h,ite_true, Item.reserved,Batch.capped,batchInput,
      forwardWidth_eq S (NeZero.pos Q),inverseWidth_eq S (NeZero.pos Q),Matrix.mul_assoc]
  simp only [h,ite_false,bypass_all _ _ _ hu,Batch.output,Batch.third,Batch.second]

end CoulombDynamics.Partition
