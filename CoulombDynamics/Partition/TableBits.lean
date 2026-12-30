module

public import CoulombDynamics.Partition.Tower
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Boolean structure constants of tower multiplication

Multiplication on two binary words is a bilinear map. Its table contains
exactly one bit per triple of coordinate indices, obtained by multiplying
the explicit basis elements of the tower.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Seed.BinaryField

open Finset

variable (D : BinaryField)

def basis (i : Fin D.digits) : D.carrier := D.bits.symm (Pi.single i 1)

def timesBit (a : Fin 2) (x : D.carrier) : D.carrier := if a = 1 then x else 0

def entry (i j m : Fin D.digits) : Fin 2 := D.bits (D.basis i * D.basis j) m

theorem bit_mul (a b : Fin 2) (x y : D.carrier) :
    D.timesBit a x * D.timesBit b y = D.timesBit (a * b) (x * y) := by
  fin_cases a <;> fin_cases b <;> simp [timesBit]

theorem bits_timesBit (a : Fin 2) (x : D.carrier) (i : Fin D.digits) :
    D.bits (D.timesBit a x) i = a * D.bits x i := by
  fin_cases a <;> simp [timesBit]

theorem bits_sum {I : Type*} [Fintype I] (f : I → D.carrier) (m : Fin D.digits) :
    D.bits (∑ i, f i) m = ∑ i, D.bits (f i) m := by
  rw [map_sum, Finset.sum_apply]

theorem expand (x : D.carrier) : (∑ i, D.timesBit (D.bits x i) (D.basis i)) = x := by
  apply D.bits.injective
  funext m
  rw [bits_sum]
  simp only [bits_timesBit, basis, AddEquiv.apply_symm_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

theorem bits_mul (x y : D.carrier) (m : Fin D.digits) :
    D.bits (x * y) m = ∑ i, ∑ j, D.bits x i * D.bits y j * D.entry i j m := by
  have he : x * y = ∑ i, ∑ j,
      D.timesBit (D.bits x i * D.bits y j) (D.basis i * D.basis j) := by
    simp_rw [← bit_mul, ← mul_sum, ← sum_mul, expand]
  rw [he]
  simp only [bits_sum, bits_timesBit, entry]

theorem bits_decode_add (x y : Fin D.digits → Fin 2) :
    D.bits (D.bits.symm x + D.bits.symm y) = x + y := by simp

theorem bits_decode_mul (x y : Fin D.digits → Fin 2) (m : Fin D.digits) :
    D.bits (D.bits.symm x * D.bits.symm y) m =
      ∑ i, ∑ j, x i * y j * D.entry i j m := by
  simp only [bits_mul, AddEquiv.apply_symm_apply]

end CoulombDynamics.Partition.Seed.BinaryField
