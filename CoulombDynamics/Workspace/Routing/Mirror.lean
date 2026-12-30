module

public import CoulombDynamics.Workspace.Routing.Orbit

/-!
# Reversing an interval about a variable midpoint

Intervals are half open. In coordinates centered at floor((a+b)/2),
the two possible reflections are -x and -1-x modulo n. Testing only
the smaller endpoint of each pair suffices.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Fin.NatCast
open scoped Classical

variable {n a b : ℕ}

def mirror (a b : ℕ) (i : Fin n) : Fin n :=
  if h : a ≤ i.val ∧ i.val < b ∧ b ≤ n then ⟨a+b-1-i.val,by omega⟩ else i

theorem mirror_val (a b : ℕ) (i : Fin n) :
    (mirror a b i).val = if a ≤ i.val ∧ i.val < b ∧ b ≤ n then a+b-1-i.val else i.val := by
  unfold mirror; split <;> simp_all

theorem mirror_twice (a b : ℕ) : Function.Involutive (mirror (n:=n) a b) := by
  intro i
  apply Fin.ext
  rw [mirror_val,mirror_val]
  split_ifs <;> omega

def turn (odd : Bool) (i : Fin n) : Fin n :=
  if odd then if h : i.val = 0 then i else ⟨n-i.val,by omega⟩ else ⟨n-1-i.val,by omega⟩

theorem turn_val (odd : Bool) (i : Fin n) :
    (turn odd i).val = if odd then if i.val = 0 then 0 else n-i.val else n-1-i.val := by
  unfold turn; split_ifs <;> simp_all

theorem turn_twice (odd : Bool) : Function.Involutive (turn (n:=n) odd) := by
  intro i
  apply Fin.ext
  rw [turn_val,turn_val]
  split_ifs <;> omega

def Inside (odd : Bool) (l : ℕ) (i : Fin n) : Prop :=
  l%2 = odd.toNat ∧ 2 * (min i (turn odd i)).val < l

theorem inside_turn (odd : Bool) (l : ℕ) (i : Fin n) :
    Inside odd l (turn odd i) ↔ Inside odd l i := by
  rw [Inside,Inside,turn_twice odd i,min_comm]

theorem inside_low (odd : Bool) (l : ℕ) (i : Fin n) (hi : i < turn odd i) :
    Inside odd l i ↔ l%2 = odd.toNat ∧ 2*i.val+1 ≤ l := by
  rw [Inside,min_eq_left hi.le,Nat.lt_iff_add_one_le]

def reflect (l : ℕ) (i : Fin n) :=
  mask (turn false) (Inside false l) (mask (turn true) (Inside true l) i)

theorem mask_val (p : Fin n → Fin n) (P : Fin n → Prop) (i : Fin n) :
    (mask p P i).val = if P i then (p i).val else i.val := by
  unfold mask; split <;> rfl

theorem reflect_even (l : ℕ) (h : l%2=0) (i : Fin n) :
    (reflect l i).val = if 2 * min i.val (n-1-i.val) < l then n-1-i.val else i.val := by
  have hh : mask (turn true) (Inside true l) i = i := by simp [mask,Inside,h]
  rw [reflect,hh,mask_val]
  simp [Inside,Fin.val_min,turn_val,h]

theorem reflect_odd (l : ℕ) (h : l%2=1) (i : Fin n) :
    (reflect l i).val =
      if i.val = 0 then 0 else if 2 * min i.val (n-i.val) < l then n-i.val else i.val := by
  have hh (j : Fin n) : mask (turn false) (Inside false l) j = j := by simp [mask,Inside,h]
  rw [reflect,hh,mask_val]
  simp only [Inside,Fin.val_min,turn_val,h]
  by_cases hi : i.val = 0 <;> simp [hi]

variable [NeZero n]

theorem add_center (i : Fin n) {c : ℕ} (hc : c < n) :
    (i + (c : Fin n)).val = if i.val+c < n then i.val+c else i.val+c-n := by
  change (i.val+c%n)%n = _
  rw [Nat.mod_eq_of_lt hc]
  split
  next h => exact Nat.mod_eq_of_lt h
  next h => rw [Nat.mod_eq_sub_mod (le_of_not_gt h),Nat.mod_eq_of_lt (by omega)]

theorem mirror_reflect (hab : a ≤ b) (hb : b ≤ n) (i : Fin n) :
    let c := (((a+b)/2 : ℕ) : Fin n)
    mirror a b (i+c) = reflect (b-a) i + c := by
  by_cases he : a = b
  · subst b
    have hr : reflect (a-a) i = i := by
      apply Fin.ext
      rw [reflect_even _ (by omega)]
      simp
    rw [hr]
    dsimp only [mirror]
    split <;> first | rfl | omega
  have hc : (a+b)/2 < n := by omega
  apply Fin.ext
  rw [mirror_val, add_center i hc, add_center _ hc]
  rcases (show (b-a)%2=0 ∨ (b-a)%2=1 by omega) with h|h
  · rw [reflect_even _ h]
    split_ifs <;> omega
  rw [reflect_odd _ h]
  split_ifs <;> omega

end CoulombDynamics.Workspace.Routing
