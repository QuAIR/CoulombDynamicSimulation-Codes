module

public import CoulombDynamics.Partition.NaturalCost
public import CoulombDynamics.Partition.Rejection

/-!
# Exact reversible child load test

The two inputs are the observed count and the new denominator. A
widened accumulator keeps all products exact. The square is used only
on the branch where the preceding subtraction cannot underflow.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Natural

open Workspace Workspace.Network Execution

variable {I : Type} [Fintype I] [DecidableEq I] {w Q N m d : ℕ}
  {x : Bits I} {count den : WordNet I w}

def guardBits (w : ℕ) := 4*w+6

def loadTest (Q N : ℕ) (count den : WordNet I w) : Network I Unit :=
  let u := guardBits w
  let D := resizeTo u den
  let M := resizeTo u count
  let md := product M D
  let n := literal I u N
  let threshold := product (literal I u (64*Q*N)) D
  let diff := minus md n
  (less n md).times (less threshold (product diff diff))

theorem load_correct (hn : N < 2^w) (hq : Q < 2^w) (hm : Reads x count m) (hd : Reads x den d) :
    (loadTest Q N count den).run x () = 1 ↔ Load.tooMany Q N d m := by
  let u := guardBits w
  have hw : w ≤ u := by unfold u guardBits; omega
  have hw₂ : 2*w ≤ u := by unfold u guardBits; omega
  have hw₃ : 3*w+6 ≤ u := by unfold u guardBits; omega
  have hw₄ : 4*w ≤ u := by unfold u guardBits; omega
  have hmd : m*d < 2^(2*w) := by
    rw [Nat.mul_comm 2, pow_mul, sq]
    exact Nat.mul_lt_mul_of_lt_of_lt hm.lt hd.lt
  have h64 : 64*Q*N < 2^(2*w+6) := by
    rw [pow_add, Nat.mul_comm 2, pow_mul, sq, Nat.mul_assoc, Nat.mul_comm 64]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hq hn) (by decide)
  have h64d : 64*Q*N*d < 2^(3*w+6) := by
    rw [show 3*w+6 = 2*w+6+w by omega, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt h64 hd.lt
  have hdiff : (m*d-N)*(m*d-N) < 2^u := by
    have h : m*d-N < 2^(2*w) := (Nat.sub_le ..).trans_lt hmd
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h h) ?_
    rw [← pow_add, show 2*w+2*w = 4*w by omega]
    exact Nat.pow_le_pow_right (by decide) hw₄
  have hr := (hm.widen hw).mul (hd.widen hw)
    (hmd.trans_le (Nat.pow_le_pow_right (by decide) hw₂))
  have hN := Reads.fixed x (hn.trans_le (Nat.pow_le_pow_right (by decide) hw))
  have hB := (Reads.fixed x (h64.trans_le (Nat.pow_le_pow_right
    (by decide) (show 2*w+6 ≤ u by omega)))).mul (hd.widen hw)
      (h64d.trans_le (Nat.pow_le_pow_right (by decide) hw₃))
  unfold loadTest Load.tooMany
  dsimp only
  rw [run_times, bit_and, hN.less_iff hr]
  by_cases h : N < m*d
  · have hs := hr.sub hN h.le
    rw [hB.less_iff (hs.mul hs hdiff), sq]
  · simp only [h, false_and]

def loadCost (w m d : ℕ) := 3*m + 4*d + 12*guardBits w + 7*w + 10*fee (guardBits w) + 7

theorem size_loadTest (Q N : ℕ) (count den : WordNet I w) :
    (loadTest Q N count den).size ≤ loadCost w count.size den.size := by
  let u := guardBits w
  let D := resizeTo u den
  let M := resizeTo u count
  let md := product M D
  let n := literal I u N
  let threshold := product (literal I u (64*Q*N)) D
  let diff := minus md n
  have h₁ := size_product M D
  have h₂ := size_product (literal I u (64*Q*N)) D
  have h₃ := size_minus md n
  have h₄ := size_less n md
  have h₅ := size_product diff diff
  have h₆ := size_less threshold (product diff diff)
  unfold loadTest loadCost
  dsimp only
  rw [size_times]
  simp only [diff,threshold,md,M,D,n,u,size_literal,size_resizeTo] at *
  omega

end CoulombDynamics.Partition.Natural
