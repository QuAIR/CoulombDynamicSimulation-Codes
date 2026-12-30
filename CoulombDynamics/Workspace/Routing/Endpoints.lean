module

public import CoulombDynamics.Workspace.Routing.Mirror
public import CoulombDynamics.Workspace.Routing.Slide

/-!
# Boolean endpoint arithmetic for interval reversal

The endpoint words have one guard bit, so their sum can be shifted right
without losing its high bit. The parity and threshold tests use their
nonnegative difference.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution

variable {X : Type} [Fintype X] [DecidableEq X] {n m w : ℕ}

structure Endpoints (X : Type) [Fintype X] [DecidableEq X] (m w : ℕ) where
  left : Network X (Fin (w+1))
  right : Network X (Fin (w+1))
  left_le : left.size ≤ m
  right_le : right.size ≤ m

def endBudget (m w : ℕ) := 4*m + 40*(w+1)^2 + 240*(w+1) + 40

namespace Endpoints

variable (e : Endpoints X m w)

def lo (z : Bits X) := value (e.left.run z)
def hi (z : Bits X) := value (e.right.run z)

def total := (e.left.fork e.right).thenNet (Network.add (w+1))

def width := (e.right.fork e.left).thenNet (Network.sub (w+1))

def center (i : Fin w) : Guard X (endBudget m w) where
  net := e.total.thenNet (Network.bit i.succ)
  size := by
    simp [total,endBudget]
    have := Network.size_add (w+1)
    have := e.left_le; have := e.right_le
    omega

def isOdd := e.width.thenNet (Network.bit 0)

def parity (odd : Bool) := if odd then e.isOdd else e.isOdd.negate

def longEnough (i : Fin n) :=
  (e.width.fork (Network.constant X (digits (w+1) (2*i.val+1)))).thenNet (Network.ge (w+1))

def test (odd : Bool) (i : Fin n) : Guard X (endBudget m w) where
  net := (e.parity odd).times (e.longEnough i)
  size := by
    have := Network.size_sub (w+1)
    have := Network.size_ge (w+1)
    have := e.left_le; have := e.right_le
    cases odd <;> simp [width,isOdd,parity,longEnough,endBudget] <;> omega

theorem width_value (z : Bits X) (h : e.lo z ≤ e.hi z) :
    value (e.width.run z) = e.hi z - e.lo z := by
  rw [width,Network.run_thenNet,Network.run_fork]
  exact Network.value_sub_of_le _ _ h

theorem center_value (z : Bits X) (h : e.lo z ≤ e.hi z) (hb : e.hi z < 2^w) :
    value (shiftWord e.center z) = (e.lo z + e.hi z)/2 := by
  have ha : e.lo z + e.hi z < 2^(w+1) := by rw [pow_succ]; omega
  have hh : value (e.total.run z) = e.lo z + e.hi z := by
    rw [total,Network.run_thenNet,Network.run_fork,Network.value_add]
    exact Nat.mod_eq_of_lt ha
  have he : shiftWord e.center z = digits w ((e.lo z + e.hi z)/2) := by
    funext i
    apply Fin.ext
    change (e.total.run z i.succ).val = _
    rw [digit_value,hh,Fin.val_succ,pow_succ',digit,Nat.div_div_eq_div_mul]
  rw [he,value_digits,Nat.mod_eq_of_lt (by omega)]

theorem parity_iff (odd : Bool) (z : Bits X) (h : e.lo z ≤ e.hi z) :
    (e.parity odd).run z () = 1 ↔ (e.hi z - e.lo z)%2 = odd.toNat := by
  have he : (e.isOdd.run z ()).val = (e.hi z - e.lo z)%2 := by
    change (e.width.run z 0).val = _
    rw [digit_value,e.width_value z h,Fin.val_zero,pow_zero,Nat.div_one]
  rw [← he]
  cases odd <;> simp only [parity, Bool.false_eq_true, ite_false, ite_true, Network.run_negate] <;>
    generalize e.isOdd.run z () = b <;> fin_cases b <;> decide

theorem longEnough_iff (i : Fin n) (z : Bits X) (h : e.lo z ≤ e.hi z) (hn : n < 2^w) :
    (e.longEnough i).run z () = 1 ↔ 2*i.val+1 ≤ e.hi z - e.lo z := by
  have hm : 2*i.val+1 < 2^(w+1) := by rw [pow_succ]; omega
  rw [longEnough, Network.run_thenNet, Network.run_fork, Network.run_constant,
    Network.run_ge, value_digits,Nat.mod_eq_of_lt hm,e.width_value z h]
  simp
  omega

theorem test_iff (odd : Bool) (i : Fin n) (hi : i < turn odd i)
    (z : Bits X) (h : e.lo z ≤ e.hi z) (hn : n < 2^w) :
    (e.test odd i).bit z = 1 ↔ Inside odd (e.hi z - e.lo z) i := by
  have hm : ∀ a b : Bit, a*b=1 ↔ a=1 ∧ b=1 := by decide
  rw [Guard.bit,test,Network.run_times,hm,e.parity_iff odd z h,e.longEnough_iff i z h hn,
    inside_low _ _ _ hi]

end Endpoints

end CoulombDynamics.Workspace.Routing
