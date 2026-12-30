module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Guard
public import CoulombDynamics.Workspace.Parallel
public import CoulombDynamics.Workspace.Borrow.Choice

/-!
# Rescanning immutable selection tests

The counter is an in-place modular accumulator, controlled at each step
by a fresh evaluation of the selector. The same arithmetic scratch is
available at every address.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [Address J] {m w : ℕ}

def weight (s : J → Guard X m) (z : Bits X) (i : J) : ℕ := ((s i).bit z).val

def loadOf (s : J → Guard X m) (z : Bits X) : ℕ := ∑ i, weight s z i

omit [Address J] in
theorem loadOf_le (s : J → Guard X m) (z : Bits X) : loadOf s z ≤ Fintype.card J := by
  unfold loadOf
  refine (Finset.sum_le_sum (fun i _ => show weight s z i ≤ 1 by unfold weight; omega)).trans_eq ?_
  simp

abbrev CountWires (X : Type) (m w : ℕ) :=
  ControlledWires (Fin w ⊕ Network.Extra w 1) X m

def countState (w : ℕ) (z : Bits X) (c : ℕ) : Bits (CountWires X m w) :=
  triple (Sum.elim (digits w c) 0) z 0

def tick (w : ℕ) (s : Guard X m) : Code (CountWires X m w) :=
  s.control (Network.translate w 1)

def tickCost (m w : ℕ) := 4*m+2+5*(48*w^2+264*w+24)

theorem tick_length (w : ℕ) (s : Guard X m) : (tick w s).length ≤ tickCost m w :=
  (s.control_length _).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 5 (Network.translate_length w 1)) _)

theorem tick_moves (w : ℕ) (s : Guard X m) (z : Bits X) (c : ℕ) :
    Moves (tick w s) (countState w z c) (countState w z (c+(s.bit z).val)) := by
  by_cases h : s.bit z = 1
  · have ht := Network.translate_moves (digits w c) 1 (Nat.succ_le_of_lt (by positivity))
    have he : digits w (value (digits w c)+1) = digits w (c+1) := by
      apply value_injective
      simp [Nat.mod_add_mod]
    rw [he] at ht
    rw [h,Fin.val_one]
    exact s.active z h ht
  have he : s.bit z = 0 := by revert h; generalize s.bit z = b; fin_cases b <;> decide
  rw [he,Fin.val_zero,add_zero]
  exact s.idle z h _ _

def countCode (w : ℕ) (s : J → Guard X m) : Code (CountWires X m w) :=
  sweep fun i => tick w (s i)

theorem count_length (w : ℕ) (s : J → Guard X m) :
    (countCode w s).length ≤ Fintype.card J * tickCost m w := by
  refine (flatMap_cost _ (fun i => tick_length w (s i)) (Address.entries _)).trans_eq ?_
  simp

theorem count_moves (w : ℕ) (s : J → Guard X m) (z : Bits X) :
    Moves (countCode w s) (countState w z 0) (countState w z (loadOf s z)) := by
  have hh (l : List J) (c : ℕ) :
      Moves (sequential (fun i => tick w (s i)) l) (countState w z c)
        (countState w z (c + (l.map (weight s z)).sum)) := by
    induction l generalizing c with
    | nil => simp [sequential]
    | cons i l ih =>
      rw [sequential,List.flatMap_cons,List.map_cons,List.sum_cons,← Nat.add_assoc]
      exact (tick_moves w _ z _).append (ih _)
  have he : 0 + ((Address.entries _).map (weight s z)).sum = loadOf s z := by simp [loadOf]
  rw [← he]
  exact hh _ _

end CoulombDynamics.Workspace.Routing
