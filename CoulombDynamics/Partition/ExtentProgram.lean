module

public import CoulombDynamics.Partition.ExtentCost
public import CoulombDynamics.Partition.Extent

/-!
# Bit and instruction budgets for a physical tree's extent query

The input to a local query is only the width of one layer and the
remaining number of uncompressed stages. No child extent is supplied.
The instruction and bit charges here cover the bottom-up additions,
including unreachable entries and both directions of a split.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution Overhead WidthCache ColorWord

set_option synthInstance.maxSize 8192

variable {N Q P H S m g w d warm : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w)

def extentDigits (leaf : Overhead) : Overhead := 2+input+rate leaf+2*input

def tableWeight (leaf : Overhead) : Overhead :=
  let cap := (input+1)*((input+1)*4)
  let size := cap*(extentDigits leaf+10)
  (2*cap+size+1)*(size+1)

def extentWork (leaf : Overhead) := input * tableWeight leaf

def extentStorage (leaf : Overhead) := input * (tableWeight leaf * (extentDigits leaf+1))

theorem tableWeight_bound (leaf : Overhead) (hd : d ≤ H) :
    WidthCache.weight d (extentDigits leaf H) ≤ tableWeight leaf H := by
  change WidthCache.weight d (extentDigits leaf H) ≤ WidthCache.weight H (extentDigits leaf H)
  unfold WidthCache.weight WidthCache.rowSize WidthCache.capacity
  gcongr

theorem localBound (S : ℕ) : LocalBound C.localSpace S (4*S*rate leaf H) := by
  intro warm x _ hx
  exact (C.localSpace_le warm x).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx))

include C in
theorem extent_bound (hd : d ≤ H) (hs : S ≤ 2*N) :
    4*S*rate leaf H * 4^d ≤ 2^(extentDigits leaf H) := by
  have ht : S ≤ 2^H := hs.trans (C.room.log.trans (Nat.pow_le_pow_right (by decide) C.room.Qle))
  have hr : rate leaf H ≤ 2^(rate leaf H) := Nat.lt_two_pow_self.le
  calc
    _ ≤ 4*2^H*2^(rate leaf H) * 4^H := by gcongr
    _ = 2^(2+H+rate leaf H+2*H) := by rw [pow_add,pow_add,pow_add,pow_mul,show 2^2 = (4:ℕ) by decide]
    _ = _ := rfl

theorem extent_query (hd : d ≤ H) (warm : ℕ) (hS : 0 < S) (hs : S ≤ 2*N) :
    answer C.localSpace (extentDigits leaf H) Q S d warm =
      Fintype.card (C.build d warm S hS hs).Aux := by
  rw [answer_eq hS (C.localBound S) (C.extent_bound hd hs) C.room.Qlo,
    ← C.space_eq d warm S hS hs]
  rfl

theorem extent_cost (hd : d ≤ H) (warm : ℕ) (hS : 0 < S) (hs : S ≤ 2*N) :
    steps C.localSpace (script Q S d d warm) ≤ extentWork leaf H ∧
    bits C.localSpace (extentDigits leaf H) (script Q S d d warm) ≤ extentStorage leaf H := by
  have hb : 4*S*rate leaf H ≤ 2^(extentDigits leaf H) :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 4^d)).trans (C.extent_bound hd hs)
  obtain ⟨hi,hw⟩ := WidthCache.costs hS (C.localBound S) hb Q d d warm
  have ht := tableWeight_bound leaf hd
  exact ⟨hi.trans (Nat.mul_le_mul hd ht),hw.trans (Nat.mul_le_mul hd (Nat.mul_le_mul_right _ ht))⟩

/-- The compiler can reserve the whole physical scratch bank by a single
bounded table lookup, even when the schedule has exponentially many calls. -/
theorem bank_query (hS : 0 < S) (hs : S ≤ 2*N) :
    let d := treeDepth Q N
    answer C.localSpace (extentDigits leaf H) Q S d 3 = Fintype.card (C.bank hS hs).Aux ∧
    steps C.localSpace (script Q S d d 3) ≤ extentWork leaf H ∧
    bits C.localSpace (extentDigits leaf H) (script Q S d d 3) ≤ extentStorage leaf H := by
  have hd := (treeDepth_le C.order_pos C.room.log).trans C.room.Qle
  exact ⟨C.extent_query hd 3 hS hs,C.extent_cost hd 3 hS hs⟩

end CoulombDynamics.Partition.Window.Driver
