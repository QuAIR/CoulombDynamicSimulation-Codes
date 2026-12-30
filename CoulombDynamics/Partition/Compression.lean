module

public import CoulombDynamics.Partition.Subsystem
public import CoulombDynamics.Partition.Prefix
public import CoulombDynamics.Execution.Clean

/-!
# Clean error from a compressed matrix

The squared norm of the full residual can be read from its Gram matrix.
Consequently it suffices to know the valid-to-valid entries of the true
unitary. The residual still includes every amplitude on invalid words.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Matrix Execution
open scoped Matrix.Norms.L2Operator Kronecker Classical

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

omit [Fintype β] [DecidableEq β] in
theorem compress_entries (A : Matrix α α ℂ) (e : β ↪ α) :
    (encode e)ᴴ * A * encode e = A.submatrix e e := by
  ext x y
  simp [Matrix.mul_apply]

theorem compress_norm (A : Matrix α α ℂ) (e : β ↪ α) :
    ‖A.submatrix e e‖ ≤ ‖A‖ := by
  have h := isometry_norm_le _ (encode_isometry e)
  rw [← compress_entries]
  refine (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h).trans ?_)
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact h

theorem inflate_norm (e : α ≃ β × γ) (A : Matrix β β ℂ) :
    ‖Subsystem.inflate e A‖ ≤ ‖A‖ := by
  refine (compress_norm _ e.toEmbedding).trans ((norm_tensor_le A (1 : Matrix γ γ ℂ)).trans ?_)
  exact mul_le_of_le_one_right (norm_nonneg _) (isometry_norm_le _ (by simp))

namespace CleanMap

def defect (B A : Matrix α α ℂ) := (1 - Bᴴ * A) - (Aᴴ * B - Aᴴ * A)

theorem defect_gram (U : Matrix β β ℂ) (hu : Uᴴ * U = 1) (e : α ↪ β)
    (A : Matrix α α ℂ) :
    (U * encode e - encode e * A)ᴴ * (U * encode e - encode e * A) =
      defect (U.submatrix e e) A := by
  rw [defect,← compress_entries,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,encode_isometry,
    ← Matrix.mul_assoc (encode e)ᴴ (encode e),encode_isometry,Matrix.one_mul]

theorem defect_norm (U : Matrix β β ℂ) (hu : Uᴴ * U = 1) (e : α ↪ β)
    (A : Matrix α α ℂ) :
    ‖defect (U.submatrix e e) A‖ = ‖U * encode e - encode e * A‖ ^ 2 := by
  rw [← defect_gram _ hu, Matrix.l2_opNorm_conjTranspose_mul_self,sq]

theorem defect_inflate (e : α ≃ β × γ) (B A : Matrix β β ℂ) :
    defect (Subsystem.inflate e B) (Subsystem.inflate e A) =
      Subsystem.inflate e (defect B A) := by
  have hs (M N : Matrix β β ℂ) :
      Subsystem.inflate e (M - N) = Subsystem.inflate e M - Subsystem.inflate e N :=
    map_sub (Subsystem.inflateL e) M N
  simp only [defect,hs,Subsystem.inflate_mul,Subsystem.inflate_one,Subsystem.inflate_star]

variable {W D : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

omit [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [Fintype D] [Fintype W] [DecidableEq D] [DecidableEq W] in
theorem outside_iff (f : D ↪ W) (e : α ↪ Bits W) (d : β ↪ Bits D) (r : α ≃ β × γ)
    (hv : ∀ x, e x ∘ f = d (r x).1)
    (hs : ∀ x y, (r x).2 = (r y).2 → rest f (e x) = rest f (e y)) (x y : α) :
    rest f (e x) = rest f (e y) ↔ (r x).2 = (r y).2 := by
  refine ⟨fun h => ?_, hs x y⟩
  let z := r.symm ((r x).1,(r y).2)
  have hz : r z = ((r x).1,(r y).2) := r.apply_symm_apply _
  have he : z = x := e.injective (bits_ext f (by rw [hv,hv,hz])
    ((hs z y (by rw [hz])).trans h.symm))
  exact he ▸ (show (r z).2 = (r y).2 by rw [hz])

omit [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
  [Fintype D] [Fintype W] [DecidableEq D] [DecidableEq W] in
theorem place_compression (f : D ↪ W) (e : α ↪ Bits W) (d : β ↪ Bits D) (r : α ≃ β × γ)
    (hv : ∀ x, e x ∘ f = d (r x).1)
    (hs : ∀ x y, (r x).2 = (r y).2 → rest f (e x) = rest f (e y)) (U : Operator D) :
    (place f U).submatrix e e = Subsystem.inflate r (U.submatrix d d) := by
  ext x y
  rw [submatrix_apply,place_apply,hv,hv,Subsystem.inflate_apply]
  simp [outside_iff f e d r hv hs]

theorem place_error (f : D ↪ W) (e : α ↪ Bits W) (d : β ↪ Bits D) (r : α ≃ β × γ)
    (hv : ∀ x, e x ∘ f = d (r x).1)
    (hs : ∀ x y, (r x).2 = (r y).2 → rest f (e x) = rest f (e y))
    (p : Program D) (A : Matrix β β ℂ) :
    ‖Program.eval (Program.onWires f p) * encode e - encode e * Subsystem.inflate r A‖ ≤
      ‖Program.eval p * encode d - encode d * A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← defect_norm _ (Program.unitary _).1,← defect_norm _ (Program.unitary _).1,
    Program.eval_onWires,place_compression f e d r hv hs,defect_inflate]
  exact inflate_norm r _

end CleanMap

end CoulombDynamics.Partition