module

public import CoulombDynamics.Execution.Gate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# One-qubit operations with explicit square roots

Each pulse acts by a phase on the negative eigenspace of a Hermitian
involution. Halving the angle gives a square root without an unspecified
choice of phase. This is the gate family used by the upper bounds.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix
open scoped ComplexConjugate

abbrev QubitOp := Matrix Bit Bit ℂ

structure Axis where
  op : QubitOp
  star : opᴴ = op
  square : op * op = 1
  /-- The constructor stores the binary probability used by the compiler. -/
  probability : ℝ
  valid : 0 ≤ probability ∧ probability ≤ 1
  entries : ∀ i j, op i j =
    if i = j then (if i = 0 then (√probability:ℂ) else -(√probability:ℂ))
    else (√(1-probability):ℂ)

namespace Axis

def twist (a : Axis) (z : ℂ) : QubitOp :=
  ((1 + z) / 2) • (1 : QubitOp) + ((1 - z) / 2) • a.op

theorem twist_mul (a : Axis) (z w : ℂ) : a.twist z * a.twist w = a.twist (z * w) := by
  simp only [twist, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, a.square]
  module

theorem twist_star (a : Axis) (z : ℂ) : (a.twist z)ᴴ = a.twist (conj z) := by
  simp [twist, a.star]

@[simp] theorem twist_one (a : Axis) : a.twist 1 = 1 := by
  unfold twist
  norm_num

@[simp] theorem twist_neg_one (a : Axis) : a.twist (-1) = a.op := by
  unfold twist
  norm_num

end Axis

structure Pulse where
  axis : Axis
  angle : ℝ

namespace Pulse

def matrix (a : Pulse) : QubitOp := a.axis.twist (Complex.exp (a.angle * Complex.I))

def inverse (a : Pulse) : Pulse := ⟨a.axis, -a.angle⟩

def half (a : Pulse) : Pulse := ⟨a.axis, a.angle / 2⟩

theorem matrix_inverse (a : Pulse) : a.inverse.matrix = a.matrixᴴ := by
  simp [matrix, inverse, Axis.twist_star, ← Complex.exp_conj]

theorem half_sq (a : Pulse) : a.half.matrix * a.half.matrix = a.matrix := by
  unfold matrix half
  dsimp only
  rw [Axis.twist_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem unitary (a : Pulse) : a.matrix ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff]
  change a.matrix * a.matrixᴴ = 1
  rw [← matrix_inverse]
  simp only [matrix, inverse, Axis.twist_mul, ← Complex.exp_add, Complex.ofReal_neg, neg_mul,
    add_neg_cancel, Complex.exp_zero, Axis.twist_one]

def reflection (a : Axis) : Pulse := ⟨a,Real.pi⟩

@[simp] theorem reflection_matrix (a : Axis) : (reflection a).matrix = a.op := by
  simp [matrix, reflection, Complex.exp_pi_mul_I]

end Pulse

def flipBit (i : Bit) : Bit := 1 - i

@[simp] theorem flip_flip (i : Bit) : flipBit (flipBit i) = i := by
  fin_cases i <;> rfl

theorem flip_eq_iff (i j : Bit) : flipBit i = j ↔ i ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

def xAxis : Axis where
  probability := 0
  valid := by norm_num
  entries := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [flipBit]
  op := Matrix.of fun i j => if flipBit i = j then 1 else 0
  star := by
    ext i j
    simp [flip_eq_iff]
    simp only [eq_comm]
  square := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (flipBit i)]
    · simp [Matrix.one_apply]
    · exact fun k _ hk => by simp [Ne.symm hk]
    · simp

def notPulse : Pulse := .reflection xAxis

theorem notPulse_matrix (i j : Bit) :
    notPulse.matrix i j = if flipBit i = j then 1 else 0 := by
  rw [notPulse, Pulse.reflection_matrix]
  rfl

theorem notPulse_mulVec (x : Bit → ℂ) (i : Bit) :
    (notPulse.matrix *ᵥ x) i = x (flipBit i) := by
  simp [Matrix.mulVec, dotProduct, notPulse_matrix]

def zAxis : Axis where
  probability := 1
  valid := by norm_num
  entries := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply]
  op := diagonal fun i => if i = 0 then 1 else -1
  star := by simp
  square := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      by_cases h : i = 0 <;> simp [h]
    · simp [h]

def phasePulse (θ : ℝ) : Pulse := ⟨zAxis,θ⟩

theorem phasePulse_matrix (θ : ℝ) :
    (phasePulse θ).matrix = diagonal (fun i => if i = 0 then 1 else
      Complex.exp ((θ : ℂ) * Complex.I)) := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases h : i = 0 <;> simp [phasePulse, Pulse.matrix, Axis.twist, zAxis, h] <;> ring
  · simp [phasePulse, Pulse.matrix, Axis.twist, zAxis, h]

end CoulombDynamics.Execution
