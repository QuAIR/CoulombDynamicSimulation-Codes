module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Explicit binary field tower

The extension generator satisfies `z² = z + a`. The coefficient of `z`
in `x² + x` is `im(x)² + im(x)` in characteristic two. Consequently the
absence of a root for `a` implies the same for `a*z` in the next extension.
Every level carries an additive equivalence with its actual bit words.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Seed

open Finset

/-- Concrete representation, with an explicit witness for the next extension. -/
structure BinaryField where
  carrier : Type
  [fld : Field carrier]
  digits : ℕ
  bits : carrier ≃+ (Fin digits → Fin 2)
  anchor : carrier
  noRoot : ∀ x : carrier, x ^ 2 ≠ anchor + 1 * x

attribute [instance] BinaryField.fld

namespace BinaryField

variable (D : BinaryField)

instance finite : Fintype D.carrier :=
  Fintype.ofEquiv _ D.bits.symm.toEquiv

/-- Integer interpretation of the field word, least significant bit first. -/
def index : D.carrier ≃ Fin (2 ^ D.digits) :=
  D.bits.toEquiv.trans finFunctionFinEquiv

theorem card : Fintype.card D.carrier = 2 ^ D.digits :=
  (Fintype.card_congr D.index).trans (Fintype.card_fin _)

theorem add_self (x : D.carrier) : x + x = 0 := by
  apply D.bits.injective
  rw [map_add, map_zero]
  funext i
  exact (show ∀ t : Fin 2, t + t = 0 by decide) (D.bits x i)

def base : BinaryField where
  carrier := ZMod 2
  digits := 1
  bits := { toEquiv := (ZMod.finEquiv 2).symm.toEquiv.trans (Equiv.funUnique (Fin 1) _).symm
            map_add' := fun _ _ => rfl }
  anchor := 1
  noRoot := by decide

/-- The binary quadratic extension in the basis `1, z`. -/
abbrev Extension := QuadraticAlgebra D.carrier D.anchor 1

def extensionBits : D.Extension ≃+ (Fin (D.digits + D.digits) → Fin 2) where
  toEquiv := ((QuadraticAlgebra.equivProd D.anchor 1).trans
    (Equiv.prodCongr D.bits.toEquiv D.bits.toEquiv)).trans (Fin.appendEquiv _ _)
  map_add' := by
    intro x y
    funext i
    change Fin.append (D.bits (x.re + y.re)) (D.bits (x.im + y.im)) i =
      Fin.append (D.bits x.re) (D.bits x.im) i + Fin.append (D.bits y.re) (D.bits y.im) i
    cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right, map_add, Pi.add_apply]

/-- The new witness is the old witness multiplied by the extension generator. -/
theorem next_noRoot (x : D.Extension) :
    x ^ 2 ≠ (⟨0, D.anchor⟩ : D.Extension) + 1 * x := by
  intro h
  have he := congrArg QuadraticAlgebra.im h
  rw [sq, QuadraticAlgebra.im_mul, mul_comm x.im x.re, D.add_self,
    zero_add, one_mul, one_mul, QuadraticAlgebra.im_add] at he
  apply D.noRoot x.im
  rw [sq, one_mul]
  exact he

def next : BinaryField :=
  let := (⟨D.noRoot⟩ : Fact (∀ x : D.carrier, x ^ 2 ≠ D.anchor + 1 * x))
  { carrier := D.Extension
    digits := D.digits + D.digits
    bits := D.extensionBits
    anchor := ⟨0, D.anchor⟩
    noRoot := D.next_noRoot }

def tower : ℕ → BinaryField
  | 0 => base
  | n + 1 => (tower n).next

@[simp] theorem tower_digits (n : ℕ) : (tower n).digits = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (tower n).digits + (tower n).digits = _
    rw [ih, pow_succ, Nat.mul_two]

theorem tower_card (n : ℕ) : Fintype.card (tower n).carrier = 2 ^ 2 ^ n := by
  rw [card, tower_digits]

end BinaryField

end CoulombDynamics.Partition.Seed
