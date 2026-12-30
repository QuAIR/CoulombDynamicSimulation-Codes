module

public import CoulombDynamics.Leaf.IntField

/-!
# Wiring equivalences for address fields

Binary conversion is compatible with product and row layouts.
The field bounds count the actual number of wires.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
namespace Tape
variable {X : Type*} {I A B α β : Type} {E : X → I → ℤ}
  {a b m J q k H : ℕ}


structure Translation (U V : Type) where
  mp : U → V
  mpr : V → U

def pair_bus {e : Bits A ≃ α} {f : Bits B ≃ β} {x : X → α × β} :
    Translation (Bus E a (fun s => (join e f).symm (x s)))
      (Bus E a (fun s => e.symm (x s).1) × Bus E a (fun s => f.symm (x s).2)) :=
  ⟨fun h => ⟨h.wire Sum.inl,h.wire Sum.inr⟩,fun h => Bus.join h.1 h.2⟩

def rows_bus {e : Bits A ≃ α} {x : X → Fin k → α} :
    Translation (Bus E a (fun s => (rows k e).symm (x s)))
      (∀ i, Bus E a (fun s => e.symm (x s i))) :=
  ⟨fun h i => h.wire (fun j => (i,j)),fun h ⟨i,j⟩ => h i j⟩

def integer_bus (hk : Nat.clog 2 k ≤ H) {x : X → Fin (binarySize k)}
    (h : Bus E a (fun s => (integer k).symm (x s))) :
    NatField E (Formula.wordCost H a) (fun s => (x s).val) := by
  have hh : Bus E a (fun s => (integer k).symm (x s)) := h
  refine (hh.word.mono ?_).congr ?_
  · unfold Formula.wordCost; gcongr
  · intro s
    exact congrArg Fin.val ((integer k).apply_symm_apply _)

def integer_write (hk : Nat.clog 2 k ≤ H) {x : X → Fin (binarySize k)}
    (h : NatField E a (fun s => (x s).val)) :
    Bus E (digitCost H a) (fun s => (integer k).symm (x s)) := by
  apply Bus.mono (a:=digitCost (Nat.clog 2 k) a)
  · refine readBits (h.congr ?_)
    intro s
    exact congrArg Fin.val ((integer k).apply_symm_apply _).symm
  · unfold digitCost; gcongr

def flag_bus {x : X → Fin 2} (h : Bus E a (fun s => bit.symm (x s))) :
    Flag E (a+4) (fun s => x s = 0) :=
  (h ()).not.congr (fun s => (show ∀ x : Fin 2, x ≠ 1 ↔ x = 0 by decide) (x s))

def bool_bus {x : X → Bool} (h : Bus E a (fun s => (bit.trans finTwoEquiv).symm (x s))) :
    Flag E a (fun s => x s) :=
  (h ()).congr (by intro s; change (finTwoEquiv.symm (x s) = 1 ↔ x s); cases x s <;> decide)

structure Bounds (m J q H : ℕ) : Prop where
  order : Nat.clog 2 q ≤ H
  index : Nat.clog 2 (q+1) ≤ H
  band : Nat.clog 2 J ≤ H
  shell : Nat.clog 2 (shellCount (2*m)) ≤ H
  slot : Nat.clog 2 (4096*m^3) ≤ H

def readCost (H a : ℕ) := Formula.wordCost H a + a + 12

def point_read {x : X → Position q} (hq : Nat.clog 2 (q+1) ≤ H)
    (h : Bus E a (fun s => (point q).symm (x s))) :
    NatField E (readCost H a) (fun s => Walk.code (x s)) := by
  obtain ⟨hu,hv⟩ := pair_bus.mp h
  have hi := integer_bus hq hu
  have hb := NatField.choose (bool_bus hv) (NatField.small E 1 le_rfl) (NatField.small E 0 le_rfl)
  refine ((((NatField.small E 2 le_rfl).mul hi).add hb).mono ?_).congr ?_
  · unfold readCost; omega
  · intro s
    by_cases he : (x s).2 <;> simp [Walk.code,he]

end Tape
end CoulombDynamics.Leaf
