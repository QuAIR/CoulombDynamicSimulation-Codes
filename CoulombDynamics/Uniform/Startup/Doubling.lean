module

public import CoulombDynamics.Uniform.MachineCost
public import CoulombDynamics.Uniform.Read

/-!
# Binary ceiling by bounded register updates
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Startup

open Machine

/- The controller compares the target with the running power. No
ceiling logarithm is an instruction. The number in the bound is used
only to prove that the test succeeds. -/

namespace Doubling

inductive Reg
  | target | index | power | again
  deriving DecidableEq, Fintype

def next : Expr Reg := .binary .add (.get .power) (.get .power)

def stepper : Reg → Expr Reg
  | .target => .get .target
  | .index => .binary .add (.get .index) (.lit 1)
  | .power => next
  | .again => .binary .lt next (.get .target)

def state (R i : ℕ) : Reg → ℕ
  | .target => R
  | .index => i
  | .power => 2^i
  | .again => if 2^i < R then 1 else 0

theorem stepper_eq (R i : ℕ) :
    step stepper (state R i) = state R (i+1) := by
  have h : 2^(i+1) = (2:ℕ)^i + 2^i := by rw [pow_succ,mul_two]
  funext j
  cases j <;> simp only [step,stepper,next,Expr.eval,Op.eval,state,h]
  rfl

theorem iterate_eq (R i : ℕ) :
    (step stepper)^[i] (state R 0) = state R i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,stepper_eq]

theorem controlled {R w : ℕ} (hr : R ≤ 2^w) : Bounded stepper (state R 0) w w := by
  intro i hi j
  rw [iterate_eq]
  have h := Nat.pow_le_pow_right (show (0:ℕ) < 2 by decide) hi
  cases j with
  | target => exact hr
  | power => exact h
  | index => exact Nat.lt_two_pow_self.le.trans h
  | again =>
    change (if 2^i < R then 1 else 0) ≤ 2^w
    split
    · exact Nat.two_pow_pos _
    exact Nat.zero_le _

def run (R w i : ℕ) := (tick stepper (Machine.width stepper w))^[i] (state R 0)

theorem values {R w i : ℕ} (hr : R ≤ 2^w) (hi : i ≤ w) :
    run R w i = state R i := by
  rw [run,(controlled hr).execute hi,iterate_eq]

/-- The first state with a zero continuation flag has index clog₂ R.
The statement includes R = 0 and R = 1. -/
theorem finish {R w : ℕ} (hr : R ≤ 2^w) :
    let d := Nat.clog 2 R
    d ≤ w ∧ run R w d .index = d ∧ run R w d .power = 2^d ∧
      run R w d .again = 0 ∧ ∀ i < d, run R w i .again = 1 := by
  intro d
  have hd : d ≤ w := Nat.clog_le_of_le_pow hr
  rw [values hr hd]
  refine ⟨hd,rfl,rfl,ite_eq_right (not_lt.mpr (Nat.le_pow_clog (by decide) R)),?_⟩
  intro i hi
  rw [values hr (hi.le.trans hd)]
  exact ite_eq_left (lt_of_not_ge (fun h => hi.not_ge (Nat.clog_le_of_le_pow h)))

end Doubling

end CoulombDynamics.Uniform.Startup
