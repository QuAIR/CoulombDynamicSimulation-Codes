module

public import CoulombDynamics.Partition.FieldCircuit
public import Mathlib.Data.Nat.Bitwise

/-!
# Packed bits of the binary tower

The low half of a word is the constant term of the quadratic
extension. The high half is the coefficient of its generator.
Addition is a word XOR, and a basis vector is a single set bit.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Field

open Execution Workspace Partition.Seed

variable {d e : ℕ}

theorem value_append (x : Word d) (y : Word e) :
    value (Fin.append x y) = value x + 2^d*value y := by
  rw [value_eq_sum,Fin.sum_univ_add,value_eq_sum,value_eq_sum,Finset.mul_sum]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,pow_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem value_add (x y : Word d) : value (x+y) = value x ^^^ value y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · let j : Fin d := ⟨i,hi⟩
    change (value (x+y)).testBit j.val = (value x ^^^ value y).testBit j.val
    rw [Nat.testBit_xor]
    simp only [Nat.testBit_eq_decide_div_mod_eq,← digit_value,Pi.add_apply]
    exact (show ∀ a b : Fin 2, decide ((a+b).val = 1) =
      (decide (a.val = 1) != decide (b.val = 1)) by decide) _ _
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_gt hi)
  rw [Nat.testBit_eq_false_of_lt ((value_lt _).trans_le h),
      Nat.testBit_eq_false_of_lt ((Nat.xor_lt_two_pow (value_lt _) (value_lt _)).trans_le h)]

def word (D : BinaryField) (x : D.carrier) := value (D.bits x)

variable (D : BinaryField)

theorem word_lt (x : D.carrier) : word D x < 2^D.digits := value_lt _

@[simp] theorem word_zero : word D 0 = 0 := by simp [word]

theorem word_add (x y : D.carrier) :
    word D (x+y) = word D x ^^^ word D y := by rw [word,map_add,value_add]; rfl

theorem word_basis (i : Fin D.digits) : word D (D.basis i) = 2^i.val := by
  simp only [word,BinaryField.basis,AddEquiv.apply_symm_apply,value_eq_sum,Pi.single_apply]
  simp [apply_ite Fin.val]

theorem word_extension (x : D.Extension) :
    word D.next x = word D x.re + 2^D.digits*word D x.im :=
  value_append (D.bits x.re) (D.bits x.im)

theorem split_low (x : D.Extension) : word D.next x % 2^D.digits = word D x.re := by
  rw [word_extension,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (word_lt _ _)]

theorem split_high (x : D.Extension) : word D.next x / 2^D.digits = word D x.im := by
  rw [word_extension,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (word_lt _ _)]
  simp

theorem extension_product (x y : D.Extension) :
    word D.next (x*y) =
    (word D (x.re*y.re) ^^^ word D (D.anchor*(x.im*y.im))) +
      2^D.digits * ((word D (x.re*y.im) ^^^ word D (x.im*y.re)) ^^^ word D (x.im*y.im)) := by
  rw [word_extension,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    mul_assoc D.anchor,one_mul,word_add,word_add,word_add]

open BinaryField

theorem anchor_top (n : ℕ) : word (tower n) (tower n).anchor * 2 = 2^(tower n).digits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change word (tower n).next (⟨0,(tower n).anchor⟩ : (tower n).Extension) * 2 =
      2^((tower n).digits + (tower n).digits)
    rw [word_extension,pow_add]
    simp only [word_zero,zero_add,mul_assoc,ih]

theorem anchor_half (n : ℕ) : 2^(tower n).digits / 2 = word (tower n) (tower n).anchor := by
  have := anchor_top n
  omega

end CoulombDynamics.Uniform.Field
