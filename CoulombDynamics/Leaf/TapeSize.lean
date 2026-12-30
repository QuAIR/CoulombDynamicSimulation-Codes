module

public import CoulombDynamics.Leaf.Tape
public import CoulombDynamics.Frame.Order

/-!
# Width of the reversible path address

The momentum cutoff enters the address through its bit length. Even in
the direct scan, the draw register depends only logarithmically on the
number of records.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

namespace Tape

variable {L n m t w J : ℕ}

theorem ceilLog_le (a : ℕ) : Nat.clog 2 a ≤ a :=
  Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)

theorem transfer_le (hm : (m : ℝ) ≤ 2^L) :
    transferSize m ≤ 14+4*L := by
  have h₁ := (ceilLog_le _).trans (shellCount_budget hm)
  have h₂ : Nat.clog 2 (4096*m^3) ≤ 12+L*3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left (show m ≤ 2^L by exact_mod_cast hm) _)
  unfold transferSize
  omega

theorem high_le (hm : (m : ℝ) ≤ 2^L) (hJ : J ≤ 8+3*L) (q : ℕ) :
    highSize m J q ≤ q + q*(3*q+29+7*L) := by
  unfold highSize
  apply Nat.add_le_add (ceilLog_le _)
  apply Nat.mul_le_mul_left
  unfold nodeSize
  have h₁ := (ceilLog_le J).trans hJ
  have h₂ := ceilLog_le (q+1)
  have h₃ := transfer_le hm
  omega

theorem initial_le (hm : (m : ℝ) ≤ 2^L) (q : ℕ) :
    initialSize m q ≤ 2*q+18+4*L := by
  unfold initialSize
  have h₁ := ceilLog_le (q+1)
  have h₂ := transfer_le hm
  omega

theorem whole_le (hw : w ≤ 2^t) (s q a : ℕ) :
    wholeSize s w q a ≤ s + (q+1) + (t+1)*(q+1) + a := by
  have h : Nat.clog 2 (w+1) ≤ t+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have h' : 0 < (2:ℕ)^t := by positivity
    omega
  unfold wholeSize
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (ceilLog_le _) _)
    (Nat.mul_le_mul_right _ h)) _

end Tape
end CoulombDynamics.Leaf
