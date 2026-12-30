module

public import CoulombDynamics.Execution.Control
public import CoulombDynamics.Execution.Basis
public import CoulombDynamics.Partition.Reservations

/-!
# Exact binary probabilities as one-qubit gates

The diagonal is real and the two off-diagonal entries agree. Thus the
preparation is a Hermitian involution and needs just one reflection pulse.
This includes probabilities exactly equal to zero or one.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Matrix Execution

structure Probability where
  val : ℝ
  property : 0 ≤ val ∧ val ≤ 1

namespace Probability

variable (p : Probability)

def first : ℂ := Real.sqrt p.val
def second : ℂ := Real.sqrt (1 - p.val)

theorem first_sq : p.first ^ 2 = p.val := by
  rw [first, ← Complex.ofReal_pow, Real.sq_sqrt p.property.1]

theorem second_sq : p.second ^ 2 = 1 - (p.val : ℂ) := by
  rw [second, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr p.property.2)]
  push_cast
  rfl

def axis : Axis where
  probability := p.val
  valid := p.property
  entries := fun _ _ => rfl
  op := Matrix.of fun i j => if i = j then (if i = 0 then p.first else -p.first) else p.second
  star := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [first, second]
  square := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← sq, first_sq, second_sq] <;> ring

def pulse : Pulse := .reflection p.axis

theorem pulse_zero (i : Bit) : p.pulse.matrix i 0 = if i = 0 then p.first else p.second := by
  rw [pulse, Pulse.reflection_matrix]
  fin_cases i <;> rfl

theorem pulse_apply (ψ : Bit → ℂ) (h : ψ 1 = 0) (i : Bit) :
    (p.pulse.matrix *ᵥ ψ) i = (if i = 0 then p.first else p.second) * ψ 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h, pulse_zero]

def forward (Q : ℕ) (h : 0 < Q) : Probability :=
  ⟨forwardShare (amplitude Q), by
    obtain ⟨ha, ha'⟩ := amplitude_bounds h
    obtain ⟨hp, hp'⟩ := forwardShare_bounds _ ha ha'.le
    exact ⟨by linarith, hp'⟩⟩

end Probability

end CoulombDynamics.Partition
