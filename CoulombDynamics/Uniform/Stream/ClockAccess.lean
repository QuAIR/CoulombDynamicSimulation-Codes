module

public import CoulombDynamics.Uniform.Stream.ClockDecode

/-!
# Online costs including the two delay ports

Each cut adds two requests and one fixed decoding tick. This charge
counts the decoding and the event traversal. Calls to the laboratory
generator at the resulting keys use its own resource certificate.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Clock

open Execution Model FinalTime.Builder Returns Returns.Streaming Machine

variable {n m g C L a : ℕ} {P : Parameters} {δ : ℝ} {r : Overhead}
    {mode : Picture} {F : Body (Register n m g (r L))} {l : Run n m g (r L)}
    {D : Reader (Register n m g (r L))} {items : List (Item (L+7) a)}

def portTime := instructions clamp 1 + 2

def portFee (r : Overhead) := fee r + Overhead.const (factor clamp+2)

def portSpace (r : Overhead) (C : ℕ) :=
  allBits r + Overhead.const (factor clamp)*(5*Overhead.input+Overhead.const C+15)

theorem parsing_cost (C L : ℕ) :
    portTime ≤ factor clamp+2 ∧ storage clamp (keyBits C L) ≤ factor clamp * (5*L+C+15) := by
  have h := Machine.costs clamp 1 (keyBits C L)
  rw [mul_one,show keyBits C L+1 = 5*L+C+15 by unfold keyBits fine; omega] at h
  exact ⟨Nat.add_le_add_right h.1 _,h.2⟩

theorem port_sizes (r : Overhead) (C : ℕ) (hl : 1 ≤ L) (ha : a ≤ L) :
    let N := limit (overhead r) L
    let u := burst r L
    let k := base r L
    let j := extra r L
    let b := Walk.cursorBits N u u
    b+(k+j+1)+(k+j+j)+(L+1)+space (clockWidth L (L+7) a)+storage clamp (keyBits C L)
      ≤ portSpace r C L :=
  Nat.add_le_add (sizes r hl ha).2.2.2 (parsing_cost C L).2

theorem Ledger.total_with_ports (h : Ledger D F P mode δ 0 0 items l) (hn : 1 ≤ n) :
    ((cost (D.journal 0 (requests F items)) + items.length * (time + portTime) : ℕ) : ℝ) ≤
      returnBound (portFee r L) n m items.length P (elapsed items) := by
  rw [Nat.mul_add,← Nat.add_assoc,Nat.cast_add]
  have h₁ : (items.length:ℝ) ≤ n*((items.length:ℝ)+elapsed items * rate n m P) :=
    (le_add_of_nonneg_right (mul_nonneg (elapsed_nonneg _) (rate_nonneg _ _ _))).trans
      (le_mul_of_one_le_left (by have := elapsed_nonneg items; have := rate_nonneg n m P; positivity)
        (by exact_mod_cast hn))
  have h₂ : (portTime:ℝ) ≤ ((factor clamp+2:ℕ):ℝ) := by exact_mod_cast (parsing_cost 0 L).1
  rw [Nat.cast_mul]
  refine (add_le_add h.total (mul_le_mul h₁ h₂ (by positivity) (by
    have := elapsed_nonneg items
    have := rate_nonneg n m P
    positivity))).trans_eq ?_
  rw [returnBound,returnBound,show portFee r L = fee r L + (factor clamp+2) from rfl]
  push_cast
  ring

end CoulombDynamics.Uniform.Clock
