module

public import CoulombDynamics.Partition.Activation
import Mathlib.Tactic.Linarith

/-!
# Products of disjoint isometries

Operator bounds for rectangular Kronecker products, including products with
a reference register on which the circuit is the identity.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

variable {ι κ μ ν : Type*}

theorem sub_tensor (A B : Matrix κ ι ℂ) (C : Matrix ν μ ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.kronecker_apply, Matrix.sub_apply, sub_mul]

theorem tensor_sub (A : Matrix κ ι ℂ) (B C : Matrix ν μ ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.kronecker_apply, Matrix.sub_apply, mul_sub]

theorem tensor_mono {A B : Matrix ι ι ℂ} {C D : Matrix μ μ ℂ}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hab : A ≤ B) (hcd : C ≤ D) : A ⊗ₖ C ≤ B ⊗ₖ D := by
  refine le_trans (b := B ⊗ₖ C) ?_ ?_
  · rw [Matrix.le_iff, ← sub_tensor]
    exact (Matrix.le_iff.mp hab).kronecker (Matrix.nonneg_iff_posSemidef.mp hc)
  · rw [Matrix.le_iff, ← tensor_sub]
    exact (Matrix.nonneg_iff_posSemidef.mp (ha.trans hab)).kronecker (Matrix.le_iff.mp hcd)

variable [DecidableEq ι] [DecidableEq μ]

theorem tensor_bound {A : Matrix ι ι ℂ} {B : Matrix μ μ ℂ} {r s : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hra : A ≤ (r : ℂ) • 1) (hsb : B ≤ (s : ℂ) • 1) :
    A ⊗ₖ B ≤ ((r * s : ℝ) : ℂ) • 1 := by
  have h := tensor_mono ha hb hra hsb
  rwa [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
    smul_smul, ← Complex.ofReal_mul] at h

variable [Fintype κ] [Fintype ν]

theorem tensor_gram (A : Matrix κ ι ℂ) (B : Matrix ν μ ℂ) (ha : Aᴴ * A = 1)
    (hb : Bᴴ * B = 1) : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ha, hb, Matrix.one_kronecker_one]

variable [Fintype ι] [Fintype μ]

theorem gram_bound (A : Matrix κ ι ℂ) : Aᴴ * A ≤ ((‖A‖ ^ 2 : ℝ) : ℂ) • 1 := by
  apply hermitian_le_identity
  · simp
  · rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]

theorem norm_tensor_le (A : Matrix κ ι ℂ) (B : Matrix ν μ ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, mul_pow]
  have ha := Matrix.posSemidef_conjTranspose_mul_self A
  have hb := Matrix.posSemidef_conjTranspose_mul_self B
  exact positive_norm_le _ _ (by positivity) (ha.kronecker hb).nonneg
    (tensor_bound ha.nonneg hb.nonneg (gram_bound A) (gram_bound B))

theorem isometry_norm_le (A : Matrix κ ι ℂ) (ha : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℂ)
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at h1
  rw [ha] at h
  have hu : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by nlinarith
  exact le_of_sq_le_sq (by rw [sq, ← h, one_pow]; exact hu) zero_le_one

theorem tensor_error (A B : Matrix κ ι ℂ) (C D : Matrix ν μ ℂ)
    {r s : ℝ} (hb : Bᴴ * B = 1) (hc : Cᴴ * C = 1)
    (hr : ‖A - B‖ ≤ r) (hs : ‖C - D‖ ≤ s) :
    ‖A ⊗ₖ C - B ⊗ₖ D‖ ≤ r + s := by
  have h := norm_sub_le_norm_sub_add_norm_sub (A ⊗ₖ C) (B ⊗ₖ C) (B ⊗ₖ D)
  rw [← sub_tensor, ← tensor_sub] at h
  refine h.trans (add_le_add ?_ ?_)
  · refine (norm_tensor_le _ _).trans ?_
    simpa using mul_le_mul hr (isometry_norm_le C hc) (norm_nonneg _) ((norm_nonneg _).trans hr)
  · refine (norm_tensor_le _ _).trans ?_
    simpa using mul_le_mul (isometry_norm_le B hb) hs (norm_nonneg _) zero_le_one

/-- A bound on an embedded map also holds on states entangled with a reference. -/
theorem reference_error (A B : Matrix κ ι ℂ) (μ : Type*) [Fintype μ] [DecidableEq μ]
    {r : ℝ} (h : ‖A - B‖ ≤ r) :
    ‖A ⊗ₖ (1 : Matrix μ μ ℂ) - B ⊗ₖ (1 : Matrix μ μ ℂ)‖ ≤ r := by
  rw [← sub_tensor]
  refine (norm_tensor_le _ _).trans ?_
  have hi := isometry_norm_le (1 : Matrix μ μ ℂ) (by simp)
  simpa using mul_le_mul h hi (norm_nonneg _) ((norm_nonneg _).trans h)

end CoulombDynamics.Partition
