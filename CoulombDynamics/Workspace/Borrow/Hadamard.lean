module

public import CoulombDynamics.Workspace.Borrow.Controlled

/-!
# Turning a negative exchange eigenstate into a clean wire

The cancellation holds pointwise in every other wire, including an
arbitrary reference. The pulse list implements first H and then X.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open scoped ComplexConjugate

def amplitude : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem amplitude_sq : amplitude ^ 2 = 1 / 2 := by
  rw [amplitude, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

@[simp] theorem amplitude_real : conj amplitude = amplitude := by simp [amplitude]

def hadamardAxis : Axis where
  probability := 1/2
  valid := by norm_num
  entries := by
    have hh : (↑(Real.sqrt (1/2)):ℂ) = amplitude := by
      rw [one_div,Real.sqrt_inv,amplitude,Complex.ofReal_inv]
    intro i j
    simp only [show (1:ℝ)-1/2=1/2 by norm_num,hh]
    fin_cases i <;> fin_cases j <;> simp
  op := Matrix.of fun i j => if i = 1 ∧ j = 1 then -amplitude else amplitude
  star := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  square := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination 2 * amplitude_sq

def hadamard : Pulse := Pulse.reflection hadamardAxis

theorem hadamard_matrix (i j : Bit) :
    hadamard.matrix i j = if i = 1 ∧ j = 1 then -amplitude else amplitude := by
  rw [hadamard, Pulse.reflection_matrix]
  rfl

theorem hadamard_mulVec (x : Bit → ℂ) (i : Bit) :
    (hadamard.matrix *ᵥ x) i = amplitude * (if i = 0 then x 0 + x 1 else x 0 - x 1) := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hadamard_matrix] <;> ring

variable {W : Type}

def clearMinus (t : W) : Code W := [.one t hadamard, .one t notPulse]

@[simp] theorem clearMinus_length (t : W) : (clearMinus t).length = 2 := rfl

variable [Fintype W] [DecidableEq W]

def ZeroAt (t : W) (ψ : Bits W → ℂ) : Prop := ∀ x, x t ≠ 0 → ψ x = 0

def MinusAt (t : W) (ψ : Bits W → ℂ) : Prop :=
  ∀ x, ψ (Function.update x t (flipBit (x t))) = -ψ x

theorem clearMinus_apply (t : W) (ψ : Bits W → ℂ) (x : Bits W) :
    (Code.eval (clearMinus t) *ᵥ ψ) x =
      amplitude * (if flipBit (x t) = 0 then line t x ψ 0 + line t x ψ 1 else
        line t x ψ 0 - line t x ψ 1) := by
  simp only [clearMinus, Code.eval_cons, Code.eval_nil, one_mul, Instruction.gate,
    ← mulVec_mulVec]
  rw [unary_mulVec, notPulse_mulVec, line_unary, hadamard_mulVec]

theorem clearMinus_clean {t : W} {ψ : Bits W → ℂ} (h : MinusAt t ψ) :
    ZeroAt t (Code.eval (clearMinus t) *ᵥ ψ) := by
  intro x hx
  have hx' : flipBit (x t) = 0 := (flip_eq_iff _ _).mpr hx
  have he := h (Function.update x t 0)
  simp only [Function.update_self, show flipBit 0 = 1 by rfl, Function.update_idem] at he
  rw [clearMinus_apply, ite_eq_left hx', line, line, he, add_neg_cancel, mul_zero]

end CoulombDynamics.Workspace.Borrow
