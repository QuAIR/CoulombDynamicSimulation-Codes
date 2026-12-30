module

public import CoulombDynamics.Uniform.Stream.ClockRenderer

/-!
# Charging a rounded interval against its own duration

The dispatch limit is determined by the public horizon. Actual access
counts scale with the duration of this call. The constant clock charge
covers both the incremental and the indexed versions.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model FinalTime.Builder Returns Returns.Streaming

variable {n m g C L a : ℕ} {P : Parameters} {h T δ : ℝ} {r : Overhead}

def burst (r : Overhead) : Overhead := charge r + 3

def fee (r : Overhead) : Overhead :=
  Walk.price (overhead r) (burst r) + Overhead.const fixed

def memory (r : Overhead) := stackPrice (overhead r) (burst r)

def driver (n g : ℕ) (hm : 1 ≤ m) (L a : ℕ) (r : Overhead) (f : ℤ) (mode : Picture) :
    Reader (Register n m g (r L)) where
  L := L
  b := L+7
  a := a
  cap := limit (overhead r) L
  rate := burst r L
  render := render n g (r L) (L+7) hm f mode

theorem cap (hi : FinalTime.Instance P n m C h δ) (hL : budgetLog n m h δ ≤ L)
    (r : Overhead) : volume n (gateBound (r L) n m P h) ≤ limit r L := by
  have hg : gateBound (r L) n m P h ≤ 2^FinalTime.gateExponent r L := by
    simpa [FinalTime.Mode.scans] using FinalTime.gate_exponent hi r hL .borrowed
  exact Nat.le_sub_of_add_le (volume_bits (electron_bits hi r hL) hg)

theorem dispatch_le (b : ℕ) :
    b*(b+2)*(3*b+2) ≤ 1+b+b*(b+2)+b*(b+2)*(2*b+1+b) := by
  nlinarith

theorem fee_bound (hn : 1 ≤ n) (hh : 0 ≤ h) {W : Type} {s : Stream (Option (Gate W))}
    {p : List (Option (Gate W))} {N : ℕ}
    (hx : Checked N (burst r L) (volume n (gateBound (overhead r L) n m P h)) s p) :
    ((cost (events N (burst r L) s) + time:ℕ):ℝ) ≤ gateBound (fee r L) n m P h := by
  let b := burst r L
  have h₁ : b*(b+2)*(3*b+2) ≤ Walk.unitLoad (burst r) L := dispatch_le b
  have h₂ := hx.bill.trans (Nat.mul_le_mul_left _ h₁)
  let X := (n:ℝ)*(1+h*rate n m P)
  have hx' : (n:ℝ) ≤ X := le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (mul_nonneg hh (rate_nonneg _ _ _)))
  have h₃ := Walk.amortize (L:=L) (G:=gateBound (overhead r L) n m P h)
    (f:=overhead r) hn hx' (by unfold X gateBound; ring) (burst r)
  have h₄ : (time:ℝ) ≤ (fixed:ℝ)*X :=
    le_trans (by exact_mod_cast (costs 0).1 : (time:ℝ) ≤ fixed)
      (le_mul_of_one_le_right (by positivity) (le_trans (by exact_mod_cast hn) hx'))
  rw [Nat.cast_add]
  refine (add_le_add (le_trans (by exact_mod_cast h₂) h₃) h₄).trans_eq ?_
  change _ = (((Walk.price (overhead r) (burst r) L+fixed:ℕ):ℝ) * n * (1+h*rate n m P))
  unfold X
  push_cast
  ring

theorem verify (hi : FinalTime.Instance P n m C h δ) (hL : budgetLog n m h δ ≤ L)
    {s : Stream (Gate (Register n m g (r L)))}
    (hs : s.Bound (charge r L) (charge r L)
        ((volume n (gateBound (overhead r L) n m P h)+1)*charge r L)) :
    Checked (limit (overhead r) L) (burst r L) (volume n (gateBound (overhead r L) n m P h))
      (delimit s) (s.emit.map some ++ [none]) := by
  let x : Walk (volume n (gateBound (overhead r L) n m P h)) (charge r L) (charge r L) s.emit :=
    ⟨s,rfl,hs⟩
  exact check (addMarker x) (cap hi hL (overhead r))

end CoulombDynamics.Uniform.Clock
