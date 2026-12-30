module

public import CoulombDynamics.Partition.Exchange

/-!
# Wiring of the two stable keys

The original key remains available for uncomputation. Its low bit
is reversed only on the second array, above the stable row number.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Exchange

open Workspace Workspace.Routing Workspace.Borrow Execution

variable {k w : ℕ}

def wide (k w : ℕ) := w + 1 + (k + 1)
abbrev Pair (k w : ℕ) := Fin (wide k w) ⊕ Fin (wide k w)
abbrev Local (k w : ℕ) := Fin (w+1) ⊕ Pair k w ⊕ Empty

def field (w : ℕ) (i : Index (k+1)) (j : Fin (wide k w)) : Source (Fin (w+1)) :=
  if h : j.val < k+1 then .literal (digits (k+1) i.val ⟨j.val,h⟩)
  else .wire ⟨j.val-(k+1), by have := j.isLt; unfold wide at *; omega⟩

theorem field_read (i : Index (k+1)) (a : ℕ) (j : Fin (wide k w)) :
    (field w i j).read (digits (w+1) a) = digits (wide k w) (a*2^(k+1)+i.val) j := by
  apply Fin.ext
  rw [digit, field]
  split
  · rename_i h
    rw [Source.read, digit]
    have hd : 2^j.val * 2 ∣ (2:ℕ)^(k+1) := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow _ h
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
    change i.val % (2^j.val * 2) / _ = _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd a), zero_add,
      Nat.mod_mod]
  · rename_i h
    rw [Source.read, digit]
    have hd : (a*2^(k+1)+i.val) / 2^(k+1) = a := by
      rw [Nat.mul_comm a, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt i.isLt, Nat.add_zero]
    conv_rhs =>
      rw [show 2^j.val = 2^(k+1) * 2^(j.val-(k+1)) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
        ← Nat.div_div_eq_div_mul, hd]

def adjust (k w : ℕ) (j : Fin (wide k w)) : Bit := if j.val = k+1 then 1 else 0

theorem toggle_digit (a : ℕ) (i : Fin (w+1)) :
    digits (w+1) (toggle a) i = digits (w+1) a i + (if i.val = 0 then 1 else 0) := by
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi]
    apply Fin.ext
    rw [Fin.val_add, digit, digit, hi, pow_zero, Nat.div_one, Nat.div_one]
    unfold toggle
    split <;> omega
  rw [ite_eq_right hi, add_zero]
  apply Fin.ext
  rw [digit, digit, show 2^i.val = 2*2^(i.val-1) by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)], ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, show toggle a / 2 = a / 2 by unfold toggle; split <;> omega]

theorem adjust_read (i : Index (k+1)) (a : ℕ) (j : Fin (wide k w)) :
    (field w i j).read (digits (w+1) a) + adjust k w j =
      digits (wide k w) (toggle a * 2^(k+1) + i.val) j := by
  rw [← field_read, field, adjust]
  split
  · rename_i h
    rw [ite_eq_right (by omega), add_zero]
    rfl
  · rw [Source.read, Source.read, toggle_digit]
    congr 1
    simp [show j.val - (k+1) = 0 ↔ j.val = k+1 by omega]

def mirror (w : ℕ) (i : Index (k+1)) : Pair k w → Source (Fin (w+1)) :=
  Sum.elim (field w i) (field w i)

def offset (k w : ℕ) : Pair k w → Source (Fin (w+1)) :=
  Sum.elim (fun _ => .literal 0) (fun j => .literal (adjust k w j))

def localCode (w : ℕ) (i : Index (k+1)) : Code (Local k w) :=
  load (mirror w i) ++ load (offset k w)

theorem local_length (w : ℕ) (i : Index (k+1)) :
    (localCode w i).length = 4 * wide k w := by
  simp [localCode, Pair]
  omega

theorem local_moves (w : ℕ) (i : Index (k+1)) (a : ℕ) :
    Moves (localCode w i) (triple (digits (w+1) a) 0 0) (triple (digits (w+1) a)
      (Sum.elim (digits (wide k w) (a * 2^(k+1) + i.val))
        (digits (wide k w) (toggle a * 2^(k+1) + i.val))) 0) := by
  let x := digits (w+1) a
  let z := fun j => (mirror w i j).read x
  have h : Moves (load (mirror w i)) (triple x 0 (0 : Bits Empty)) (triple x z 0) := by
    simpa only [Moves, Pi.zero_apply, zero_add] using load_sends (mirror w i) x 0 (0 : Bits Empty)
  refine h.append ?_
  unfold Moves
  convert load_sends (offset k w) x z (0 : Bits Empty) using 2
  funext j
  rcases j with j | j
  · exact ((congrArg (· + (0 : Bit)) (field_read i a j)).trans (add_zero _)).symm
  · exact (adjust_read i a j).symm

end CoulombDynamics.Partition.Exchange
