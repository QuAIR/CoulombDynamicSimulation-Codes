module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Selection

/-!
# Averaging with a concrete parallel Hadamard layer

The selection matrix is conjugated by a uniform preparation on its
actual finite bit register. A single block compression takes the mean.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Frame
open scoped Kronecker ComplexConjugate

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] {W : Type} [Fintype W] [Address W] [DecidableEq W]

theorem norm_embedding (e : ι ↪ κ) : ‖encode e‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (encode e)
  rw [encode_isometry] at h
  nlinarith [unitary_norm_le (one_mem (unitaryGroup ι ℂ))]

theorem compression_contracts (e : ι ↪ κ) (V : Matrix κ κ ℂ) :
    ‖(encode e)ᴴ * V * encode e‖ ≤ ‖V‖ := by
  apply (Matrix.l2_opNorm_mul _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (norm_embedding _)).trans
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_embedding e)

theorem block_unitary_bound (s₀ : σ) (V : Counter.Call ι σ) (hv : Vᴴ * V = 1) :
    ‖block s₀ V‖ ≤ 1 := by
  rw [← block_encode]
  apply (compression_contracts _ _).trans
  apply unitary_norm_le
  rw [mem_unitaryGroup_iff, mul_eq_one_comm]
  exact hv

def uniformLayer (κ : Type*) [DecidableEq κ] (W : Type) [Fintype W] [Address W] [DecidableEq W] :
    Matrix (κ × Bits W) (κ × Bits W) ℂ :=
  (1 : Matrix κ κ ℂ) ⊗ₖ Code.eval (hadamardAll W)

theorem uniformLayer_unitary (κ : Type*) [Fintype κ] [DecidableEq κ]
    (W : Type) [Fintype W] [Address W] [DecidableEq W] :
    (uniformLayer κ W)ᴴ * uniformLayer κ W = 1 := by
  rw [uniformLayer, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    conjTranspose_one, one_mul, show (Code.eval (hadamardAll W))ᴴ * Code.eval (hadamardAll W) = 1
      from (Code.unitary _).1, Matrix.one_kronecker_one]

omit [Fintype κ] in
theorem uniformLayer_zero (x y : κ) (a : Bits W) :
    uniformLayer κ W (x,a) (y,0) = if x = y then flatAmplitude W else 0 := by
  change (1 : Matrix κ κ ℂ) x y * Code.eval (hadamardAll W) a 0 = _
  rw [Matrix.one_apply, hadamardAll_zero, ite_mul, one_mul, zero_mul]
  rfl

def uniformSelect (V : Bits W → Matrix κ κ ℂ) :=
  (uniformLayer κ W)ᴴ * blockDiagonal V * uniformLayer κ W

theorem uniformSelect_unitary (V : Bits W → Matrix κ κ ℂ) (hv : ∀ a, (V a)ᴴ * V a = 1) :
    (uniformSelect V)ᴴ * uniformSelect V = 1 := by
  have h := uniformLayer_unitary κ W
  have h' := mul_eq_one_comm.mp h
  have hb : (blockDiagonal V)ᴴ * blockDiagonal V = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hv]
    exact blockDiagonal_one
  rw [uniformSelect, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (uniformLayer κ W), h', one_mul,
    ← Matrix.mul_assoc (blockDiagonal V)ᴴ, hb, one_mul, h]

theorem uniformSelect_block (V : Bits W → Matrix κ κ ℂ) :
    block (0 : Bits W) (uniformSelect V) = average V := by
  ext i j
  rw [block_apply, uniformSelect, Matrix.mul_apply, Fintype.sum_prod_type]
  have h (x : κ) (a : Bits W) :
      ((uniformLayer κ W)ᴴ * blockDiagonal V) (i,0) (x,a) = flatAmplitude W * V a i x := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, uniformLayer_zero,
      blockDiagonal_apply, apply_ite (starRingEnd ℂ)]
  simp only [h, uniformLayer_zero, mul_ite, mul_zero]
  simp only [← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [average_apply, average, Complex.real_smul, ← flatAmplitude_sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem compression_mean (e : ι ↪ κ) (V : Bits W → Matrix κ κ ℂ) :
    let I := encode (e.trans (signalInput κ (0 : Bits W)))
    Iᴴ * uniformSelect V * I =
      average (fun w => (encode e)ᴴ * V w * encode e) := by
  ext x y
  rw [compression_apply, average_apply]
  change block (0 : Bits W) (uniformSelect V) (e x) (e y) = _
  rw [uniformSelect_block, average_apply]
  exact average_congr fun w => (compression_apply e (V w) x y).symm

end CoulombDynamics.Leaf
