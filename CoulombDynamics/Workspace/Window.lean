module

public import CoulombDynamics.Workspace.Binary

/-!
# Fixed windows, zero extension and shifts
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution

variable {r s : ℕ}

def window (r s k : ℕ) : Network (Fin r) (Fin s) :=
  wiring fun i => if h : k+i.val < r then .wire ⟨_,h⟩ else .literal 0

theorem run_window (x : Word r) (s k : ℕ) :
    (window r s k).run x = digits s (value x / 2^k) := by
  funext i
  apply Fin.ext
  rw [digit, Nat.div_div_eq_div_mul, ← pow_add]
  unfold window wiring
  dsimp only
  split
  · exact digit_value x _
  · rename_i h
    have ht := (value_lt x).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt h))
    rw [Nat.div_eq_of_lt ht]
    rfl

@[simp] theorem size_window (r s k : ℕ) : (window r s k).size = s := by simp [window]

def resize (r s : ℕ) := window r s 0

@[simp] theorem run_resize (x : Word r) (s : ℕ) :
    (resize r s).run x = digits s (value x) := by
  simp [resize, run_window]

@[simp] theorem size_resize (r s : ℕ) : (resize r s).size = s := size_window r s 0

theorem value_resize (x : Word r) (h : r ≤ s) :
    value ((resize r s).run x) = value x := by
  rw [run_resize, value_digits, Nat.mod_eq_of_lt
    ((value_lt x).trans_le (Nat.pow_le_pow_right (by decide) h))]

/-- Left shift with a prescribed low bit, discarding overflow. -/
def doublePlus (w : ℕ) : Network (Fin w ⊕ Unit) (Fin w) :=
  route fun i => if h : i.val = 0 then .inr () else .inl ⟨i.val - 1, by omega⟩

theorem run_doublePlus (x : Word r) (b : Bit) :
    (doublePlus r).run (Sum.elim x (fun _ => b)) = digits r (2 * value x + b.val) := by
  funext i
  apply Fin.ext
  rw [digit, doublePlus, run_route, Function.comp_apply]
  split
  · rename_i h
    rw [h, pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    rfl
  · rename_i h
    let j : Fin r := ⟨i.val-1,by omega⟩
    have e : i.val = j.val + 1 := by dsimp [j]; omega
    change (x j).val = _
    rw [digit_value, e, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt b.isLt, add_zero]

@[simp] theorem size_doublePlus (w : ℕ) : (doublePlus w).size = w := by simp [doublePlus]

end CoulombDynamics.Workspace.Network
