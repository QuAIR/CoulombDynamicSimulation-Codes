module

public import CoulombDynamics.Partition.Moment
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Overflow on a coherent prefix

An overflow test is a diagonal projection on the signal. Bounding its pullback
by a scalar identity controls the full input space simultaneously.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Real

/-- Reserved capacity in equation `eq:cap`. -/
def capacity (p δ : ℝ) (S : ℕ) : ℕ := min S ⌈(p + δ) * S⌉₊

theorem exceeds_threshold {p δ : ℝ} {S u : ℕ} (hu : u ≤ S) (ho : capacity p δ S < u) :
    (p + δ) * S < u := by
  have hceil : ⌈(p + δ) * S⌉₊ < u := (min_lt_iff.mp ho).resolve_left (not_lt.mpr hu)
  exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hceil)

variable {ι κ : Type*} [DecidableEq κ]

/-- A reversible test with outcome one precisely on excessive loads. -/
def overflow (u : κ → ℕ) (c : ℕ) : Matrix κ κ ℂ :=
  Matrix.diagonal fun i => if c < u i then 1 else 0

theorem overflow_adjoint (u : κ → ℕ) (c : ℕ) : (overflow u c)ᴴ = overflow u c := by
  rw [overflow, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

theorem overflow_square [Fintype κ] (u : κ → ℕ) (c : ℕ) :
    overflow u c * overflow u c = overflow u c := by
  rw [overflow, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

/-- The pointwise exponential Markov argument as an operator inequality. -/
theorem overflow_le_exp (u : κ → ℕ) (c : ℕ) (b t : ℝ) (ht : 0 ≤ t)
    (hb : ∀ i, c < u i → b ≤ u i) :
    overflow u c ≤ (exp (-(t * b)) : ℂ) • expLoad u t := by
  rw [Matrix.le_iff, overflow, expLoad, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
    Matrix.posSemidef_diagonal_iff]
  intro i
  rw [sub_nonneg, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← exp_add]
  split
  · rename_i h
    have hpos : 0 ≤ -(t * b) + t * u i := by
      nlinarith [mul_le_mul_of_nonneg_left (hb i h) ht]
    have h1 : (1 : ℝ) ≤ exp (-(t * b) + t * u i) := one_le_exp_iff.mpr hpos
    exact Complex.real_le_real.mpr h1
  · exact Complex.zero_le_real.mpr (exp_pos _).le

variable [Fintype κ] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Bound on the entire overflow effect, hence on its probability for every
unit vector. No product-state hypothesis appears. -/
theorem overflow_effect_le (V : Matrix κ ι ℂ) (u : κ → ℕ) (p h δ w : ℝ) (S : ℕ)
    (hd : h < δ) (hw : 0 < w) (hu : ∀ i, u i ≤ S) (hm : HasMoment V u (p + h) w S) :
    Vᴴ * overflow u (capacity p δ S) * V ≤
      (exp (-2 * (δ - h) ^ 2 * S / w) : ℂ) • 1 := by
  let t := 4 * (δ - h) / w
  have ht : 0 ≤ t := by unfold t; exact div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr hd.le)) hw.le
  have hmark := overflow_le_exp u (capacity p δ S) ((p + δ) * S) t ht
    (fun i hi => (exceeds_threshold (hu i) hi).le)
  have hs := sandwich_mono V hmark
  rw [Matrix.mul_smul, Matrix.smul_mul] at hs
  have hres := hs.trans (scale_mono (exp_pos _).le (hm t ht))
  rw [smul_smul, ← Complex.ofReal_mul, ← exp_add, capacity_exponent p h δ S w hw] at hres
  exact hres

/-- The square root of the probability is the amplitude cost of an overflow. -/
theorem overflow_amplitude_le (V : Matrix κ ι ℂ) (u : κ → ℕ) (p h δ w : ℝ) (S : ℕ)
    (hd : h < δ) (hw : 0 < w) (hu : ∀ i, u i ≤ S) (hm : HasMoment V u (p + h) w S) :
    ‖overflow u (capacity p δ S) * V‖ ≤ exp (-((δ - h) ^ 2 * S / w)) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, sq, ← exp_add]
  refine positive_norm_le _ _ (exp_pos _).le (Matrix.posSemidef_conjTranspose_mul_self _).nonneg ?_
  rw [Matrix.conjTranspose_mul, overflow_adjoint, Matrix.mul_assoc,
    ← Matrix.mul_assoc (overflow _ _), overflow_square, ← Matrix.mul_assoc,
    show -((δ - h) ^ 2 * S / w) + -((δ - h) ^ 2 * S / w) =
      -2 * (δ - h) ^ 2 * S / w by ring]
  exact overflow_effect_le V u p h δ w S hd hw hu hm

end CoulombDynamics.Partition
