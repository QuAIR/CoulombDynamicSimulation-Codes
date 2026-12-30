module

public import CoulombDynamics.Uniform.Stream.ClockSchedule

/-!
# Sizes of the delay and dispatch counters

The control state between two cuts consists of a clock accumulator.
Within a cut the bounds include the radix, the remaining fuel and the
packed depth-first cursor. The time-machine storage bound includes
the input and output banks as well as the expression stack.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Clock

open Execution Model FinalTime.Builder FinalTime Returns Returns.Streaming

variable {a b n u L : ℕ}

theorem fuel_bits (ha : n+1 ≤ 2^a) (hb : u+4 ≤ 2^b) :
    Walk.fuel n u < 2^(a+b+b) := by
  rw [Walk.fuel,pow_add,pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul ha (by omega)) (by omega)
    (by positivity)

theorem radix_bits (ha : n+1 ≤ 2^a) (hb : u+4 ≤ 2^b) :
    Walk.radix n u < 2^(a+b+1) := by
  unfold Walk.radix
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (Walk.digitBits_le ha hb))

open Overhead

def base (r : Overhead) := const ((overhead r).slope+6)*Overhead.input + 2

def extra (r : Overhead) := const (burst r+4).slope*Overhead.input

def allBits (r : Overhead) :=
  memory r + (base r+extra r+1) + (base r+extra r+extra r) + (Overhead.input+1) +
    const fixed*(3*Overhead.input+10)

theorem base_limit (r : Overhead) (L : ℕ) :
    limit (overhead r) L + 1 ≤ 2^base r L := by
  change 2^base r L - 1 + 1 ≤ 2^base r L
  have := Nat.two_pow_pos (base r L)
  omega

theorem sizes (r : Overhead) (hl : 1 ≤ L) (ha : a ≤ L) :
    let N := limit (overhead r) L
    let u := burst r L
    let k := base r L
    let j := extra r L
    let b := Walk.cursorBits N u u
    Walk.fuel N u < 2^(k+j+j) ∧ Walk.radix N u < 2^(k+j+1) ∧
    2^a < 2^(L+1) ∧
    b+(k+j+1)+(k+j+j)+(L+1)+space (clockWidth L (L+7) a) ≤ allBits r L := by
  have hc := base_limit r L
  have hb : burst r L + 4 ≤ 2^extra r L := (burst r+4).bits L hl
  refine ⟨fuel_bits hc hb,radix_bits hc hb,Nat.pow_lt_pow_right (by decide) (by omega),?_⟩
  have ht := (clock_cost 1 L (L+7) a).2.trans
    (Nat.mul_le_mul_left fixed (show L+(L+7)+a+3 ≤ 3*L+10 by omega))
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (limit_fits (overhead r) (burst r) hl) _) _) _) ht

end CoulombDynamics.Uniform.Clock
