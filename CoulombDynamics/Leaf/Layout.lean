module

public import CoulombDynamics.Leaf.Switched
public import CoulombDynamics.Workspace.Counter
public import CoulombDynamics.Workspace.Reflection

/-!
# Physical register of a grid segment

The signal comes first among auxiliary wires, followed by the failure
counter, the rejection flag, and the coins. The mathematical branch
index is represented exactly, including when the counter is empty.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace

namespace Layout

def countBits (p : ℕ) := Nat.clog 2 (p+1)

abbrev Extra (S : Type) (p b c : ℕ) := S ⊕ Fin (countBits p) ⊕ Unit ⊕ Grid.CoinWires p b c
abbrev All (D S : Type) (p b c : ℕ) := D ⊕ Extra S p b c
abbrev Reg (D S : Type) (p b c : ℕ) := Grid.Register (Bits D) (Bits S) p b c
abbrev Joint (D S : Type) (p : ℕ) := ((Bits D × Bits S) × Fin (Grid.capacity p))

variable {D S : Type} {p b c : ℕ}

def counter (p : ℕ) : Fin (Grid.capacity p) ≃ Workspace.Word (countBits p) :=
  finFunctionFinEquiv.symm

@[simp] theorem counter_value (i : Fin (Grid.capacity p)) : value (counter p i) = i.val := by
  change ((counter p).symm (counter p i)).val = i.val
  rw [Equiv.symm_apply_apply]

@[simp] theorem counter_zero (p : ℕ) : counter p 0 = 0 := by
  apply value_injective
  simp

theorem counter_succ (i : Fin (Grid.capacity p)) :
    digits (countBits p) (value (counter p i)+1) = counter p (i+1) := by
  apply value_injective
  rw [value_digits, counter_value, counter_value, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rfl

def encodeReg (D S : Type) (p b c : ℕ) : Reg D S p b c ↪ Bits (All D S p b c) where
  toFun x := Sum.elim x.1.1.1.1 (Sum.elim x.1.1.1.2 (Sum.elim (counter p x.1.1.2)
    (Sum.elim (fun _ => x.1.2) x.2)))
  inj' := by
    intro x y h
    refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_) ?_
    · exact funext (fun d => congrFun h (.inl d))
    · exact funext (fun s => congrFun h (.inr (.inl s)))
    · exact (counter p).injective (funext (fun i => congrFun h (.inr (.inr (.inl i)))))
    · exact congrFun h (.inr (.inr (.inr (.inl ()))))
    · exact funext (fun i => congrFun h (.inr (.inr (.inr (.inr i)))))

theorem start (D S : Type) (p b c : ℕ) :
    (Grid.start (Bits D) (0 : Bits S) p b c).trans (encodeReg D S p b c) =
      pad D (Extra S p b c) := by
  apply Function.Embedding.ext
  intro x
  funext i
  rcases i with d|s|i|f|u
  · rfl
  · rfl
  · exact congrFun (counter_zero p) i
  · rfl
  · rfl

theorem countBits_le (p : ℕ) : countBits p ≤ p := by
  unfold countBits
  apply Nat.clog_le_of_le_pow
  exact Nat.lt_two_pow_self

variable [Fintype S]

@[simp] theorem card_extra (S : Type) [Fintype S] (p b c : ℕ) :
    Fintype.card (Extra S p b c) =
      Fintype.card S + (countBits p + (1 + ((p+1)+((p+1)*b+c)))) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_unit, Grid.card_coinWires]

end Layout
end CoulombDynamics.Leaf
