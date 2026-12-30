module

public import CoulombDynamics.Partition.Tower
public import CoulombDynamics.Partition.Coupling
public import CoulombDynamics.Partition.Parameters

/-!
# Choosing and encoding the common binary seed

The extension degree is the least power of two whose field cardinality
covers the required precision. All nodes can use the same coefficient bits.
Indices are explicitly injected into field words by zero extension.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Seed

open ColorWord
open scoped Classical

def height (R : ℕ) := Nat.clog 2 (Nat.clog 2 R)

def chosen (R : ℕ) := BinaryField.tower (height R)

def requirement (slots peak Q : ℕ) := slots * peak * 2 ^ (2 * Q)

theorem chosen_large (R : ℕ) : R ≤ 2 ^ (chosen R).digits := by
  rw [chosen, BinaryField.tower_digits]
  exact (Nat.le_pow_clog (by decide : 1 < 2) R).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog (by decide : 1 < 2) _))

theorem chosen_minimal {R n : ℕ} (h : R ≤ 2 ^ 2 ^ n) :
    (chosen R).digits ≤ 2 ^ n := by
  rw [chosen, BinaryField.tower_digits]
  exact Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow (Nat.clog_le_of_le_pow h))

theorem chosen_digits {R n : ℕ} (h : R ≤ 2 ^ n) :
    (chosen R).digits ≤ 2 * n + 1 := by
  rw [chosen, BinaryField.tower_digits, height]
  have hn := Nat.clog_le_of_le_pow h
  by_cases he : Nat.clog 2 R ≤ 1
  · rw [Nat.clog_of_right_le_one he, pow_zero]
    omega
  have h1 := Nat.pow_pred_clog_lt_self 2 (lt_of_not_ge he)
  have h2 := Nat.clog_pos (by decide : 1 < 2) (lt_of_not_ge he)
  have heq : 2 ^ Nat.clog 2 (Nat.clog 2 R) =
      2 ^ (Nat.clog 2 (Nat.clog 2 R)).pred * 2 := by
    rw [← pow_succ, show (Nat.clog 2 (Nat.clog 2 R)).pred + 1 = Nat.clog 2 (Nat.clog 2 R)
      from Nat.succ_pred_eq_of_pos h2]
  rw [heq]
  omega

def seedLength (slots peak Q P : ℕ) :=
  2 * Q * P * (chosen (requirement slots peak Q)).digits

/-- Cubic bound with explicit dependence on the exponent controlling record count. -/
theorem seedLength_le {slots peak Q c : ℕ} (hQ : 4 ≤ Q) (hs : slots ≤ 2 ^ (c * Q))
    (hb : peak ≤ 8192 * Q ^ 4) :
    seedLength slots peak Q (Q + 1) ≤ 4 * (2 * c + 20) * Q ^ 3 := by
  have hb' : peak ≤ 2 ^ (13 + Q * 4) := by
    rw [pow_add, pow_mul]
    exact hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _))
  have hR : requirement slots peak Q ≤ 2 ^ (c * Q + (13 + Q * 4) + 2 * Q) := by
    rw [requirement, pow_add, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hb')
  have hd : (chosen (requirement slots peak Q)).digits ≤ (2 * c + 20) * Q := by
    refine (chosen_digits hR).trans ?_
    rw [add_mul, mul_assoc]
    omega
  have hk : 2 * Q * (Q + 1) ≤ 4 * Q ^ 2 := by nlinarith
  exact (Nat.mul_le_mul hk hd).trans_eq (by ring)

theorem inner_seedLength {slots Q : ℕ} (hQ : 4 ≤ Q) (hs : slots ≤ 2 ^ Q) :
    seedLength slots (maxColors Q) Q (Q + 1) ≤ 88 * Q ^ 3 := by
  exact seedLength_le (c := 1) hQ (by simpa using hs) (maxColors_bounds hQ).2

namespace BinaryField

variable (D : BinaryField)

def address {V : Type*} {s : ℕ} (idx : V ↪ Fin s) (hs : s ≤ 2 ^ D.digits) : V ↪ D.carrier :=
  ⟨fun v => D.index.symm (Fin.castLE hs (idx v)), fun _ _ h =>
    idx.injective (Fin.ext (congrArg (@Fin.val (2 ^ D.digits)) (D.index.symm.injective h)))⟩

@[simp] theorem address_bits {V : Type*} {s : ℕ} (idx : V ↪ Fin s) (hs : s ≤ 2 ^ D.digits)
    (v : V) : D.index (D.address idx hs v) = Fin.castLE hs (idx v) :=
  D.index.apply_symm_apply _

/-- The layout of the retained Hadamard bits. -/
def coefficients (k : ℕ) :
    (Fin k × Fin D.digits → Fin 2) ≃ (Fin k → D.carrier) where
  toFun x i := D.bits.symm fun j => x (i, j)
  invFun a p := D.bits (a p.1) p.2
  left_inv x := by funext p; simp
  right_inv a := by funext i; simp

@[simp] theorem coefficients_bits {k : ℕ} (x : Fin k × Fin D.digits → Fin 2)
    (i : Fin k) (j : Fin D.digits) : D.bits (D.coefficients k x i) j = x (i, j) := by
  simp [coefficients]

end BinaryField

end CoulombDynamics.Partition.Seed
