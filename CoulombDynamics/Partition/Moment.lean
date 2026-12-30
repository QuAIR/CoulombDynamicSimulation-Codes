module

public import CoulombDynamics.Partition.Tensor
public import CoulombDynamics.Partition.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module

/-!
# Operator moment of the active width

The moment on the product input space factors as a Kronecker product. The
upper bound thus holds before an input is chosen, including entangled inputs.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Real

variable {ι κ μ ν : Type*} [DecidableEq κ]

/-- Active width on each basis vector of the labelled signal. -/
def labelLoad (v : ℕ) (x : κ × Fin 4) : ℕ := if x.2 = 0 then v else 0

/-- Combine simultaneous groups by adding their widths on each joint basis vector. -/
def addLoad (u : κ → ℕ) (v : ν → ℕ) (x : κ × ν) : ℕ := u x.1 + v x.2

/-- Diagonal exponential of a computational-basis load. -/
def expLoad (u : κ → ℕ) (t : ℝ) : Matrix κ κ ℂ :=
  Matrix.diagonal fun i => (exp (t * u i) : ℂ)

theorem active_diagonal :
    active κ = Matrix.diagonal (fun x => if x.2 = 0 then 1 else 0) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [active, Matrix.blockDiagonal_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h : j = l
  · subst l
    by_cases h' : j = 0 <;> simp [h', Matrix.one_apply]
  · simp [h]

theorem expLoad_label (v : ℕ) (t : ℝ) :
    expLoad (labelLoad (κ := κ) v) t =
      1 + ((exp (t * v) - 1 : ℝ) : ℂ) • active κ := by
  rw [active_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i.2 = 0 <;>
      simp [expLoad, labelLoad, hi]
  · simp [expLoad, h]

theorem expLoad_tensor [DecidableEq ν] (u : κ → ℕ) (v : ν → ℕ) (t : ℝ) :
    expLoad (addLoad u v) t = expLoad u t ⊗ₖ expLoad v t := by
  simp only [expLoad, Matrix.diagonal_kronecker_diagonal, addLoad,
    Nat.cast_add, mul_add, Real.exp_add, Complex.ofReal_mul]

variable [Fintype κ]

/-- Moment pulled back to the data space before the first call. -/
def loadMoment (V : Matrix κ ι ℂ) (u : κ → ℕ) (t : ℝ) : Matrix ι ι ℂ :=
  Vᴴ * expLoad u t * V

theorem loadMoment_nonneg (V : Matrix κ ι ℂ) (u : κ → ℕ) (t : ℝ) :
    0 ≤ loadMoment V u t := by
  have h : (expLoad u t).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (Real.exp_pos (t * u i)).le)
  exact (h.conjTranspose_mul_mul_same V).nonneg

theorem loadMoment_tensor [Fintype ν] [DecidableEq ν]
    (A : Matrix κ ι ℂ) (B : Matrix ν μ ℂ) (u : κ → ℕ) (v : ν → ℕ) (t : ℝ) :
    loadMoment (A ⊗ₖ B) (addLoad u v) t = loadMoment A u t ⊗ₖ loadMoment B v t := by
  rw [loadMoment, expLoad_tensor, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rfl

variable [DecidableEq ι]

/-- Scalar domination of every nonnegative exponential moment. `S` includes
all reserved slots and `w` bounds the length of each item. -/
def HasMoment (V : Matrix κ ι ℂ) (u : κ → ℕ) (p w : ℝ) (S : ℕ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    loadMoment V u t ≤ (exp ((t * p + t ^ 2 * w / 8) * S) : ℂ) • 1

theorem HasMoment.tensor [Fintype ν] [DecidableEq ν] [DecidableEq μ]
    {A : Matrix κ ι ℂ} {B : Matrix ν μ ℂ} {u : κ → ℕ} {v : ν → ℕ}
    {p w : ℝ} {S T : ℕ} (ha : HasMoment A u p w S) (hb : HasMoment B v p w T) :
    HasMoment (A ⊗ₖ B) (addLoad u v) p w (S + T) := by
  intro t ht
  rw [loadMoment_tensor, Nat.cast_add, mul_add, exp_add]
  exact tensor_bound (loadMoment_nonneg _ _ _) (loadMoment_nonneg _ _ _) (ha t ht) (hb t ht)

theorem HasMoment.enlarge {V : Matrix κ ι ℂ} {u : κ → ℕ} {p p' w : ℝ} {S T : ℕ}
    (h : HasMoment V u p w S) (hp : 0 ≤ p) (hp' : p ≤ p') (hw : 0 ≤ w) (hs : S ≤ T) :
    HasMoment V u p' w T := by
  intro t ht
  refine (h t ht).trans (identity_mono (exp_le_exp.mpr ?_))
  have hp0 := hp.trans hp'
  gcongr

/-- A single group has an operator moment dominated by the Bernoulli moment,
even when `p` is an error allowance larger than one. -/
theorem label_moment (V : Matrix (κ × Fin 4) ι ℂ) (v : ℕ) (p w : ℝ)
    (hp : 0 ≤ p) (hv : (v : ℝ) ≤ w) (hi : Vᴴ * V = 1)
    (he : effect (active κ) V ≤ (p : ℂ) • 1) :
    HasMoment V (labelLoad v) p w v := by
  let q := min p 1
  have hq : 0 ≤ q := le_min hp zero_le_one
  have hq' : q ≤ 1 := min_le_right _ _
  have hqp : q ≤ p := min_le_left _ _
  have hact : effect (active κ) V ≤ (q : ℂ) • 1 := by
    rcases le_total p 1 with h | h
    · simpa only [q, min_eq_left h] using he
    · simpa [q, min_eq_right h] using
        (effect_bounds _ _ active_adjoint active_square hi).2
  intro t ht
  have hpos : 0 ≤ exp (t * v) - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  rw [loadMoment, expLoad_label, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.add_mul, hi, Matrix.smul_mul]
  have h := scale_mono hpos hact
  rw [smul_smul, ← Complex.ofReal_mul] at h
  refine (add_le_add_right h (1 : Matrix ι ι ℂ)).trans ?_
  have hb := bernoulli_width_bound q t w v hq hq' (by positivity) hv
  have hupper : exp ((t * q + t ^ 2 * w / 8) * v) ≤ exp ((t * p + t ^ 2 * w / 8) * v) := by
    gcongr
  simpa only [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul] using
    (identity_mono (ι := ι) (hb.trans hupper))

end CoulombDynamics.Partition
