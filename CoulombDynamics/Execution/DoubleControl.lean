module

public import CoulombDynamics.Execution.Elementary

/-!
# Two controls for five logical gates

Both control polarities are parameters. The intermediate change of a control
wire is undone before the last pulse. The proof is on arbitrary amplitudes.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix

variable {W : Type}

def doubleControl (t c d : W) (htc : t ≠ c) (htd : t ≠ d) (hcd : c ≠ d)
    (b s : Bit) (a : Pulse) : Program W :=
  [binary t c htc b a.half, binary c d hcd s notPulse,
    binary t c htc b a.half.inverse, binary c d hcd s notPulse, binary t d htd s a.half]

theorem doubleControl_length (t c d : W) (htc : t ≠ c) (htd : t ≠ d) (hcd : c ≠ d)
    (b s : Bit) (a : Pulse) : (doubleControl t c d htc htd hcd b s a).length = 5 := rfl

variable [DecidableEq W]

def toggle (c d : W) (s : Bit) (x : Bits W) : Bits W :=
  if x d = s then Function.update x c (flipBit (x c)) else x

@[simp] theorem toggle_twice (c d : W) (hcd : c ≠ d) (s : Bit) (x : Bits W) :
    toggle c d s (toggle c d s x) = x := by
  by_cases h : x d = s <;> simp [toggle, h, hcd.symm]

theorem toggle_update (t c d : W) (htc : t ≠ c) (htd : t ≠ d)
    (s : Bit) (x : Bits W) (i : Bit) :
    toggle c d s (Function.update x t i) = Function.update (toggle c d s x) t i := by
  by_cases h : x d = s <;> simp [toggle, htc.symm, htd.symm, h, Function.update_comm htc]

theorem line_self (t : W) (x : Bits W) (ψ : Bits W → ℂ) :
    line t x ψ (x t) = ψ x := by simp [line]

omit [DecidableEq W] in
theorem controlled_halves (a : Pulse) (i j b s : Bit) :
    whenBit s a.half.matrix j *
        (whenBit b a.half.inverse.matrix (if j = s then flipBit i else i) *
          whenBit b a.half.matrix i) =
      whenBit s (whenBit b a.matrix i) j := by
  have h : a.half.matrixᴴ * a.half.matrix = 1 := a.half.unitary.1
  have k : a.half.matrix * a.half.matrixᴴ = 1 := a.half.unitary.2
  by_cases hj : j = s <;> by_cases hi : i = b <;>
    simp [whenBit, Pulse.matrix_inverse, hj, hi, flip_eq_iff, h, k, Pulse.half_sq]

variable [Fintype W]

theorem cnot_mulVec (c d : W) (hcd : c ≠ d) (s : Bit) (ψ : Bits W → ℂ) (x : Bits W) :
    ((binary c d hcd s notPulse).eval *ᵥ ψ) x = ψ (toggle c d s x) := by
  rw [binary_mulVec]
  by_cases h : x d = s <;> simp [whenBit, h, toggle, notPulse_mulVec, line]

theorem line_toggle (t c d : W) (htc : t ≠ c) (htd : t ≠ d) (hcd : c ≠ d)
    (s : Bit) (ψ : Bits W → ℂ) (x : Bits W) :
    line t x ((binary c d hcd s notPulse).eval *ᵥ ψ) = line t (toggle c d s x) ψ := by
  funext i
  rw [line, cnot_mulVec, toggle_update t c d htc htd]
  rfl

theorem line_doubleControl (t c d : W) (htc : t ≠ c) (htd : t ≠ d) (hcd : c ≠ d)
    (b s : Bit) (a : Pulse) (ψ : Bits W → ℂ) (x : Bits W) :
    line t x (Program.eval (doubleControl t c d htc htd hcd b s a) *ᵥ ψ) =
      whenBit s (whenBit b a.matrix (x c)) (x d) *ᵥ line t x ψ := by
  simp only [doubleControl, Program.eval_cons, Program.eval_nil, one_mul, ← mulVec_mulVec]
  rw [line_binary, line_toggle t c d htc htd, line_binary, line_toggle t c d htc htd,
    line_binary, toggle_twice c d hcd, mulVec_mulVec, mulVec_mulVec]
  have h : toggle c d s x c = if x d = s then flipBit (x c) else x c := by
    by_cases hd : x d = s <;> simp [toggle, hd]
  rw [h, mul_assoc, controlled_halves]

theorem doubleControl_mulVec (t c d : W) (htc : t ≠ c) (htd : t ≠ d) (hcd : c ≠ d)
    (b s : Bit) (a : Pulse) (ψ : Bits W → ℂ) (x : Bits W) :
    (Program.eval (doubleControl t c d htc htd hcd b s a) *ᵥ ψ) x =
      (whenBit s (whenBit b a.matrix (x c)) (x d) *ᵥ line t x ψ) (x t) := by
  rw [← line_doubleControl, line_self]

end CoulombDynamics.Execution
