module

public import CoulombDynamics.Partition.Compiler
import Mathlib.Tactic.Linarith

/-!
# Clean-prefix estimates for recursive calls

Approximation is used only on the clean input subspace of the current batch.
Parent labels remain arbitrary, and a held routing transcript can be coherent.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Execution

variable {ι κ μ L : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype L] [DecidableEq L]

omit [DecidableEq κ] in
theorem norm_mul_unitary (A : Matrix κ ι ℂ) (U : Matrix ι ι ℂ) (hu : Uᴴ * U = 1) :
    ‖A * U‖ = ‖A‖ := by
  classical
  have hu' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hu
  rw [← Matrix.l2_opNorm_conjTranspose (A * U), Matrix.conjTranspose_mul,
    norm_mul_isometry Uᴴ _ hu', Matrix.l2_opNorm_conjTranspose]

/-- An inverse call has the same error even if the forward call has leakage. -/
theorem inverse_clean_error (W : Matrix κ κ ℂ) (E : Matrix κ ι ℂ) (U : Matrix ι ι ℂ)
    (hw : Wᴴ * W = 1) (hu : Uᴴ * U = 1) :
    ‖Wᴴ * E - E * Uᴴ‖ = ‖W * E - E * U‖ := by
  have hw' : W * Wᴴ = 1 := mul_eq_one_comm.mp hw
  rw [← norm_mul_isometry W (Wᴴ * E - E * Uᴴ) hw, Matrix.mul_sub,
    ← Matrix.mul_assoc W Wᴴ, hw', Matrix.one_mul, ← Matrix.mul_assoc W E,
    ← norm_mul_unitary _ U hu, Matrix.sub_mul, Matrix.mul_assoc (W * E), hu,
    Matrix.mul_one, norm_sub_rev]

omit [DecidableEq κ] in
theorem restrict_clean_error (W : Matrix κ κ ℂ) (E : Matrix κ ι ℂ) (U : Matrix ι ι ℂ)
    (X : Matrix ι μ ℂ) {r : ℝ} (hx : Xᴴ * X = 1) (h : ‖W * E - E * U‖ ≤ r) :
    ‖W * (E * X) - E * (U * X)‖ ≤ r := by
  rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc E, ← Matrix.sub_mul]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  simpa using mul_le_mul h (isometry_norm_le X hx) (norm_nonneg _) ((norm_nonneg _).trans h)

theorem block_positive (A : L → Matrix ι ι ℂ) (ha : ∀ i, 0 ≤ A i) :
    0 ≤ Matrix.blockDiagonal A := by
  choose B hb using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ha i)
  have h : A = fun i => (B i)ᴴ * B i := funext hb
  rw [h, Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_conjTranspose]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).nonneg

theorem block_mono {A B : L → Matrix ι ι ℂ} (h : ∀ i, A i ≤ B i) :
    Matrix.blockDiagonal A ≤ Matrix.blockDiagonal B := by
  rw [← sub_nonneg, ← Matrix.blockDiagonal_sub]
  exact block_positive _ fun i => sub_nonneg.mpr (h i)

omit [DecidableEq κ] in
theorem block_norm_le (A : L → Matrix κ ι ℂ) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ i, ‖A i‖ ≤ r) : ‖Matrix.blockDiagonal A‖ ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
  refine positive_norm_le _ _ (sq_nonneg _) (Matrix.posSemidef_conjTranspose_mul_self _).nonneg ?_
  rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_smul]
  apply block_mono
  intro i
  exact (gram_bound _).trans (identity_mono (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2))

omit [DecidableEq κ] in
/-- A coherent sum over all routing keys is bounded by the largest branch
error. There is no multiplicative factor counting keys. -/
theorem coherent_key_error (A B : L → Matrix κ ι ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, ‖A i - B i‖ ≤ r) :
    ‖Matrix.blockDiagonal A - Matrix.blockDiagonal B‖ ≤ r := by
  rw [← Matrix.blockDiagonal_sub]
  exact block_norm_le _ r hr h

namespace Surround

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Prefix for the first call, after the first routing operation. -/
def prefix₁ (C : Surround W) (E : Matrix (Bits W) ι ℂ) := Program.eval C.enter.gates * E

/-- Prefix supplied to the inverse call when previous calls are ideal. -/
def prefix₂ (C : Surround W) (E : Matrix (Bits W) ι ℂ) (F : Operator W) :=
  Program.eval C.toInverse.gates * (F * C.prefix₁ E)

/-- Prefix supplied to the last forward call. -/
def prefix₃ (C : Surround W) (E : Matrix (Bits W) ι ℂ) (F I : Operator W) :=
  Program.eval C.toLast.gates * (Iᴴ * C.prefix₂ E F)

/-- Run the local circuit with exact children. -/
def exactChildren (C : Surround W) (E : Matrix (Bits W) ι ℂ) (F I : Operator W) :=
  Program.eval C.leave.gates * (F * C.prefix₃ E F I)

/-- Whole-batch replacement in chronological order. The three prefix
estimates can include parent signals and an arbitrary reference. -/
theorem fill_error_distinct (C : Surround W) (F I : Timed W) (U V : Operator W)
    (E T : Matrix (Bits W) ι ℂ) (r i s : ℝ)
    (h1 : ‖Program.eval F.gates * C.prefix₁ E - U * C.prefix₁ E‖ ≤ r)
    (h2 : ‖(Program.eval I.gates)ᴴ * C.prefix₂ E U - Vᴴ * C.prefix₂ E U‖ ≤ i)
    (h3 : ‖Program.eval F.gates * C.prefix₃ E U V - U * C.prefix₃ E U V‖ ≤ r)
    (hlocal : ‖C.exactChildren E U V - T‖ ≤ s) :
    ‖Program.eval (C.fill F I).gates * E - T‖ ≤ 2 * r + i + s := by
  have hmid := replace_same _ _ _ (Program.unitary C.toInverse.gates).1 h1
  have hi : ((Program.eval I.gates)ᴴ)ᴴ * (Program.eval I.gates)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact (Program.unitary I.gates).2
  have hmid' := replace_step _ _ _ _ hi hmid h2
  have hlast := replace_same _ _ _ (Program.unitary C.toLast.gates).1 hmid'
  have hlast' := replace_step _ _ _ _ (Program.unitary F.gates).1 hlast h3
  have hout := replace_same _ _ _ (Program.unitary C.leave.gates).1 hlast'
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ hlocal)
  rw [fill_eval]
  simp only [Matrix.mul_assoc]
  exact hout.trans (by linarith)

/-- Equation `eq:batch-error` at one split with a common child bound. -/
theorem fill_error (C : Surround W) (F I : Timed W) (U V : Operator W)
    (E T : Matrix (Bits W) ι ℂ) (r s : ℝ)
    (h1 : ‖Program.eval F.gates * C.prefix₁ E - U * C.prefix₁ E‖ ≤ r)
    (h2 : ‖(Program.eval I.gates)ᴴ * C.prefix₂ E U - Vᴴ * C.prefix₂ E U‖ ≤ r)
    (h3 : ‖Program.eval F.gates * C.prefix₃ E U V - U * C.prefix₃ E U V‖ ≤ r)
    (hlocal : ‖C.exactChildren E U V - T‖ ≤ s) :
    ‖Program.eval (C.fill F I).gates * E - T‖ ≤ 3 * r + s :=
  (C.fill_error_distinct F I U V E T r r s h1 h2 h3 hlocal).trans (by linarith)

end Surround

end CoulombDynamics.Partition
