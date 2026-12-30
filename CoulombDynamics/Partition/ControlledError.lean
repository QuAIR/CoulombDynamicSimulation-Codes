module

public import CoulombDynamics.Partition.Compression

/-!
# A coherent residual bound with key-dependent child spaces

The local register may encode different numbers of electrons for each
key. The outside register retains the key. A single operator estimate for
the common physical gate table then holds for arbitrary superpositions.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.CleanMap

open Matrix Execution
open scoped Matrix.Norms.L2Operator Classical

variable {α κ W D : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

def fixed (e : (α × κ) ↪ Bits W) (z : κ) : α ↪ Bits W where
  toFun x := e (x,z)
  inj' := fun _ _ h => congrArg Prod.fst (e.injective h)

theorem defect_blocks (B A : κ → Matrix α α ℂ) :
    defect (blockDiagonal B) (blockDiagonal A) =
      blockDiagonal (fun z => defect (B z) (A z)) := by
  unfold defect
  rw [blockDiagonal_conjTranspose,blockDiagonal_conjTranspose,
    ← blockDiagonal_mul,← blockDiagonal_mul,← blockDiagonal_mul,
    ← blockDiagonal_one,← blockDiagonal_sub,← blockDiagonal_sub,← blockDiagonal_sub]
  rfl

omit [Fintype α] [DecidableEq α] [Fintype κ] in
theorem place_blocks (f : D ↪ W) (e : (α × κ) ↪ Bits W)
    (hs : ∀ x y, rest f (e x) = rest f (e y) → x.2 = y.2) (U : Operator D) :
    (place f U).submatrix e e =
      blockDiagonal (fun z => (place f U).submatrix (fixed e z) (fixed e z)) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [blockDiagonal_apply]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    rfl
  rw [ite_eq_right h,submatrix_apply,place_apply,ite_eq_right (mt (hs _ _) h),mul_zero]

variable [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] {ε : ℝ}

theorem controlled_error (f : D ↪ W) (e : (α × κ) ↪ Bits W)
    (hs : ∀ x y, rest f (e x) = rest f (e y) → x.2 = y.2)
    (p : Program D) (A : κ → Matrix α α ℂ) (hε : 0 ≤ ε)
    (h : ∀ z, ‖Program.eval (Program.onWires f p) * encode (fixed e z) -
      encode (fixed e z) * A z‖ ≤ ε) :
    ‖Program.eval (Program.onWires f p) * encode e - encode e * blockDiagonal A‖ ≤ ε := by
  apply le_of_sq_le_sq _ hε
  rw [← defect_norm _ (Program.unitary _).1,Program.eval_onWires,
    place_blocks f e hs,defect_blocks]
  refine block_norm_le _ _ (sq_nonneg _) fun z => ?_
  rw [← Program.eval_onWires, defect_norm _ (Program.unitary _).1]
  exact pow_le_pow_left₀ (norm_nonneg _) (h z) _

end CoulombDynamics.Partition.CleanMap
