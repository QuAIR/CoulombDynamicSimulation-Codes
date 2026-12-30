module

public import CoulombDynamics.Partition.SeedWidth
public import CoulombDynamics.Partition.FieldCircuit

/-!
# Reversible color evaluation at one site

The input contains the field address and all retained coefficient words.
We evaluate by Horner's rule, multiply the integer result by the palette
size at double precision and keep the upper half. The final XOR circuit
restores all scratch registers, including intermediate field values.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Seed

open Execution Workspace Workspace.Network Workspace.Borrow

variable {d b k : ℕ}

/-- Integer multiplication and the upper half of its double-width result. -/
def radix (d b : ℕ) : Network (Fin d) (Fin d) :=
  (((resize d (d + d)).fork (constant _ (digits (d + d) b))).thenNet
    (Network.mul (d + d))).thenNet (window (d + d) d d)

theorem run_radix (hb : b < 2 ^ d) (x : Word d) :
    (radix d b).run x = digits d (b * value x / 2 ^ d) := by
  have h : 2 ^ d ≤ (2 : ℕ) ^ (d + d) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : value x * b < 2 ^ (d + d) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (value_lt x) hb
  rw [radix, run_thenNet, run_thenNet, run_fork, run_constant, run_mul, run_window,
    value_resize _ (by omega), value_digits (d + d) b, Nat.mod_eq_of_lt (hb.trans_le h),
    value_digits, Nat.mod_eq_of_lt hm, Nat.mul_comm (value x)]

theorem size_radix (d b : ℕ) : (radix d b).size ≤ 104 * d ^ 3 + 324 * d ^ 2 + 53 * d := by
  simp only [radix, size_thenNet, size_fork, size_resize, size_constant, size_window,
    Fintype.card_sum, Fintype.card_fin]
  nlinarith [size_mul (d + d)]

theorem floorColor_val (b : ℕ) [NeZero b] {M : ℕ} (x : Fin M) :
    (floorColor b x).val = b * x.val / M := by
  have he (u : Fin b) : (ZMod.finEquiv b u).val = u.val := by
    cases b with
    | zero => exact u.elim0
    | succ b => rfl
  rw [floorColor, he, digit_val, Fin.val_zero, zero_add]

namespace BinaryField

variable (D : BinaryField)

/-- One field address followed by the seed. -/
abbrev Input (k : ℕ) := Fin D.digits ⊕ (Fin k × Fin D.digits)

def evaluator (k : ℕ) : Network (D.Input k) (Fin D.digits) :=
  D.horner Sum.inl (fun i j => .inr (i, j))

def site (k b : ℕ) : Network (D.Input k) (Fin D.digits) :=
  (D.evaluator k).thenNet (radix D.digits b)

theorem run_evaluator (p : D.carrier) (a : Bits (Fin k × Fin D.digits)) :
    (D.evaluator k).run (Sum.elim (D.bits p) a) =
      D.bits (evaluate (D.coefficients k a) p) := by
  refine D.run_horner _ _ _ _ _ rfl ?_
  intro i
  funext j
  exact (D.coefficients_bits a i j).symm

theorem run_site [NeZero b] (hb : b < 2 ^ D.digits) (p : D.carrier)
    (a : Bits (Fin k × Fin D.digits)) :
    (D.site k b).run (Sum.elim (D.bits p) a) =
      Workspace.digits D.digits (floorColor b (D.index (evaluate (D.coefficients k a) p))).val := by
  rw [site, run_thenNet, run_evaluator, run_radix hb, floorColor_val]
  rfl

theorem run_address [NeZero b] (hb : b < 2 ^ D.digits) {V : Type*} {s : ℕ}
    (idx : V ↪ Fin s) (hs : s ≤ 2 ^ D.digits) (v : V)
    (a : Bits (Fin k × Fin D.digits)) :
    (D.site k b).run (Sum.elim (Workspace.digits D.digits (idx v).val) a) =
      Workspace.digits D.digits (actual b D.index (D.address idx hs) (D.coefficients k a) v).val := by
  have he : Workspace.digits D.digits (idx v).val = D.bits (D.address idx hs v) := by
    apply value_injective
    rw [value_digits, Nat.mod_eq_of_lt ((idx v).isLt.trans_le hs)]
    exact (congrArg Fin.val (D.address_bits idx hs v)).symm
  rw [he]
  exact D.run_site hb _ _

def networkCost (d k : ℕ) := siteCost d k + (104 * d ^ 3 + 324 * d ^ 2 + 53 * d) + d

theorem size_site (k b : ℕ) : (D.site k b).size ≤ networkCost D.digits k := by
  rw [site, size_thenNet, Fintype.card_fin]
  exact Nat.add_le_add_right (Nat.add_le_add (D.size_horner _ _) (size_radix _ _)) _

/-- Circuit semantics on the full address, seed, arbitrary XOR destination
and clean work array. The same statement includes an all-zero destination. -/
theorem site_circuit [NeZero b] (hb : b < 2 ^ D.digits) {V : Type*} {s : ℕ}
    (idx : V ↪ Fin s) (hs : s ≤ 2 ^ D.digits) (v : V)
    (a : Bits (Fin k × Fin D.digits)) (y : Word D.digits) :
    let x := Sum.elim (Workspace.digits D.digits (idx v).val) a
    let out := Workspace.digits D.digits (actual b D.index (D.address idx hs) (D.coefficients k a) v).val
    Moves (D.site k b).xorOut (triple x y 0) (triple x (y + out) 0) := by
  have h := (D.site k b).xorOut_moves (Sum.elim (Workspace.digits D.digits (idx v).val) a) y
  rw [D.run_address hb idx hs v a] at h
  exact h

theorem site_gates (k b : ℕ) :
    (D.site k b).xorOut.length ≤ 2 * networkCost D.digits k + D.digits := by
  rw [length_xorOut, Fintype.card_fin]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left _ ((cost_le _).trans (D.size_site k b))) _

theorem site_scratch (k b : ℕ) :
    Fintype.card (Fin D.digits ⊕ (D.site k b).Mem) ≤ D.digits + networkCost D.digits k := by
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.add_le_add_left ((memory_le _).trans (D.size_site k b)) _

end BinaryField

end CoulombDynamics.Partition.Seed
