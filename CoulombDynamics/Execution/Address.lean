module

public import CoulombDynamics.Execution.Registers
public import Mathlib.Data.ZMod.Basic

/-!
# Explicit, compositional wire numbering and streaming traversal
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Function

/-- Eager cardinality computation is unnecessary. Each bounded register
has a binary index, including the temporary registers of a network. -/
class Address (X : Type) where
  extent : ℕ
  key : X ≃ Fin extent

namespace Address

variable {X Y : Type}

instance (n : ℕ) : Address (Fin n) := ⟨n,Equiv.refl _⟩
instance : Address Empty := ⟨0,finZeroEquiv.symm⟩
instance : Address Unit := ⟨1,finOneEquiv.symm⟩
instance : Address Bool := ⟨2,finTwoEquiv.symm⟩
instance (n : ℕ) [NeZero n] : Address (ZMod n) := ⟨n,(ZMod.finEquiv n).toEquiv.symm⟩

instance [Address X] [Address Y] : Address (X ⊕ Y) :=
  ⟨_,(Equiv.sumCongr key key).trans finSumFinEquiv⟩

instance [Address X] [Address Y] : Address (X × Y) :=
  ⟨_,(Equiv.prodCongr key key).trans finProdFinEquiv⟩

instance [Address X] : Address (Option X) :=
  ⟨_,(Equiv.optionCongr key).trans (finSuccEquiv _).symm⟩

instance [Address X] [Address Y] : Address (X → Y) :=
  ⟨_,(Equiv.arrowCongr key key).trans finFunctionFinEquiv⟩

variable [Fintype X] [Address X]

theorem card_eq (X : Type) [Fintype X] [Address X] :
    Fintype.card X = extent X := (Fintype.card_congr (key (X:=X))).trans (Fintype.card_fin _)

def number (X : Type) [Fintype X] [Address X] : X ≃ Fin (Fintype.card X) :=
  key.trans (finCongr (card_eq X).symm)

/-- Each index can be read on demand, in either direction. -/
def entries (X : Type) [Fintype X] [Address X] := List.ofFn (number X).symm

@[simp] theorem length (X : Type) [Fintype X] [Address X] :
    (entries X).length = Fintype.card X := List.length_ofFn

@[simp] theorem mem (x : X) : x ∈ entries X :=
  List.mem_ofFn.mpr ((number X).symm.surjective x)

theorem nodup (X : Type) [Fintype X] [Address X] :
    (entries X).Nodup := List.nodup_ofFn.mpr (number X).symm.injective

@[simp] theorem toFinset [DecidableEq X] : (entries X).toFinset = Finset.univ := by
  ext
  simp

@[simp] theorem sum {R : Type*} [AddCommMonoid R] (f : X → R) :
    ((entries X).map f).sum = ∑ x, f x := by
  classical
  rw [← List.sum_toFinset f (nodup _),toFinset]

@[simp] theorem prod {R : Type*} [CommMonoid R] (f : X → R) :
    ((entries X).map f).prod = ∏ x, f x := by
  classical
  rw [← List.prod_toFinset f (nodup _),toFinset]

theorem forward (i : Fin (Fintype.card X)) :
    (entries X)[i.val]? = some ((number X).symm i) := by
  simp [entries,i.isLt]

theorem reverse (i : Fin (Fintype.card X)) :
    (entries X).reverse[i.val]? = some ((number X).symm i.rev) := by
  rw [List.getElem?_reverse (by simp),length]
  rw [show Fintype.card X - 1 - i.val = i.rev.val by rw [Fin.val_rev]; omega]
  exact forward i.rev

end Address

end CoulombDynamics.Execution
