module

public import CoulombDynamics.Frame.Window

/-!
# Unique shell addresses in either direction

The wide and narrow samplers both have total decoders on padded slots.
A success must satisfy the original tests and reproduce the chosen slot
when encoded again. This discards wrong ties, signs, parity and padding
without duplicating a transfer. The sign of a zero output is fixed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open CoulombDynamics.Model


abbrev FullSlot (r : ℕ) := Fin 3 → Fin (4 * r)
abbrev NarrowSlot (r : ℕ) (B : ℝ) :=
  Fin 3 × Bool × (Fin 2 → Fin (4 * r)) × Fin (offsetCount r B)

def packCoordinate {r : ℕ} (x : ℤ) (h : x.natAbs < 2 * r) : Fin (4 * r) :=
  ⟨(x + 2 * r).toNat, by omega⟩

def readCoordinate {r : ℕ} (x : Fin (4 * r)) : ℤ := (x.val : ℤ) - 2 * r

@[simp] theorem read_packCoordinate {r : ℕ} (x : ℤ) (h : x.natAbs < 2 * r) :
    readCoordinate (packCoordinate x h) = x := by
  simp only [readCoordinate, packCoordinate]
  omega

def packFull {r : ℕ} (ν : Lattice) (h : boxRadius ν < 2 * r) : FullSlot r :=
  fun k => packCoordinate (ν k) ((natAbs_le_boxRadius ν k).trans_lt h)

def readFull {r : ℕ} (slot : FullSlot r) : Lattice :=
  fun k => readCoordinate (slot k)

@[simp] theorem read_packFull {r : ℕ} (ν : Lattice) (h : boxRadius ν < 2 * r) :
    readFull (packFull ν h) = ν := by
  ext k
  simp [readFull, packFull]

/-- The high endpoint, less the slot offset, determines the absolute
longitudinal output. Parity is checked by the re-encoding test. -/
def readNarrow {r : ℕ} {B : ℝ} (u : Lattice) (slot : NarrowSlot r B) : Lattice :=
  let a := slot.1
  let v := fun k => readCoordinate (slot.2.2.1 k)
  let z := upperRoot u B a v - slot.2.2.2.val
  let x : ℤ := if slot.2.1 then z else -(z : ℤ)
  Fin.insertNth (α := fun _ => ℤ) a ((x - u a) / 2) v

def packNarrow {u ν : Lattice} {r : ℕ} {B : ℝ}
    (h : Candidate u r B ν) (hr : 0 < r) (hn : B < (r : ℝ)^2) : NarrowSlot r B :=
  let x := relativeOut u ν
  let a := firstAxis x
  (a, decide (0 ≤ x a), packFull ν h.upper ∘ a.succAbove,
    ⟨upperRoot u B a (ν ∘ a.succAbove) - (x a).natAbs, h.offset_lt hr hn⟩)

theorem read_packNarrow {u ν : Lattice} {r : ℕ} {B : ℝ}
    (h : Candidate u r B ν) (hr : 0 < r) (hn : B < (r : ℝ)^2) :
    readNarrow u (packNarrow h hr hn) = ν := by
  let x := relativeOut u ν
  let a := firstAxis x
  have htr : (fun k => readCoordinate ((packFull ν h.upper ∘ a.succAbove) k)) =
      (ν ∘ a.succAbove) := by
    funext k
    simp [packFull]
  have hl : (x a).natAbs ≤ upperRoot u B a (ν ∘ a.succAbove) := (h.root_bounds a).1
  let y := upperRoot u B a (ν ∘ a.succAbove) -
    (upperRoot u B a (ν ∘ a.succAbove) - (x a).natAbs)
  have hy : y = (x a).natAbs := Nat.sub_sub_self hl
  have hx : (if decide (0 ≤ x a) then (y : ℤ) else -(y : ℤ)) = x a := by
    rw [hy]
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  have haxis : (x a - u a) / 2 = ν a := by
    unfold x
    rw [relativeOut_apply]
    omega
  simp only [readNarrow, packNarrow]
  rw [htr]
  change Fin.insertNth (α := fun _ => ℤ) a
    (((if decide (0 ≤ x a) then (y : ℤ) else -(y : ℤ)) - u a) / 2) (ν ∘ a.succAbove) = ν
  rw [hx, haxis]
  exact Fin.insertNth_self_removeNth _ _

/-- An address system on a specified domain. Invalid slots are projected
out by a canonical return test. -/
structure Addresses (A : Type*) (valid : Lattice → Prop) where
  pack : ∀ ν, valid ν → A
  read : A → Lattice
  read_pack : ∀ ν h, read (pack ν h) = ν

namespace Addresses

variable {A : Type*} {valid : Lattice → Prop} (a : Addresses A valid)

def Accepted (slot : A) : Prop := ∃ h : valid (a.read slot), a.pack (a.read slot) h = slot

theorem accepted_pack (ν : Lattice) (h : valid ν) : a.Accepted (a.pack ν h) := by
  let f : {v // valid v} → A := fun v => a.pack v.val v.property
  have hd := a.read_pack ν h
  have hv : valid (a.read (a.pack ν h)) := hd.symm ▸ h
  refine ⟨hv, ?_⟩
  change f ⟨_, hv⟩ = f ⟨ν, h⟩
  exact congrArg f (Subtype.ext hd)

theorem unique {ν : Lattice} (h : valid ν) (slot : A) :
    a.Accepted slot ∧ a.read slot = ν ↔ slot = a.pack ν h := by
  constructor
  · rintro ⟨⟨h', he⟩, rfl⟩
    exact he.symm
  · rintro rfl
    exact ⟨a.accepted_pack ν h, a.read_pack ν h⟩

include a in
theorem count_le [Fintype A] (s : Finset Lattice) (hs : ∀ v ∈ s, valid v) :
    s.card ≤ Fintype.card A := by
  let f : ↥s → A := fun v => a.pack v.val (hs v.val v.property)
  have hinj : Function.Injective f := by
    intro v w hv
    apply Subtype.ext
    simpa only [f, a.read_pack] using congrArg a.read hv
  simpa using Fintype.card_le_of_injective f hinj

end Addresses

def fullAddresses (u : Lattice) (r : ℕ) (B : ℝ) :
    Addresses (FullSlot r) (Candidate u r B) where
  pack ν h := packFull ν h.upper
  read := readFull
  read_pack ν h := read_packFull ν h.upper

def narrowAddresses (u : Lattice) (r : ℕ) (B : ℝ) (hr : 0 < r) (hn : B < (r : ℝ)^2) :
    Addresses (NarrowSlot r B) (Candidate u r B) where
  pack _ h := packNarrow h hr hn
  read := readNarrow u
  read_pack _ h := read_packNarrow h hr hn

theorem full_card (r : ℕ) : Fintype.card (FullSlot r) = (4 * r)^3 := by
  simp [FullSlot]

theorem narrow_card (r : ℕ) (B : ℝ) :
    Fintype.card (NarrowSlot r B) = 6 * (4 * r)^2 * offsetCount r B := by
  simp [NarrowSlot, Fintype.card_prod]
  ring

end CoulombDynamics.Frame
