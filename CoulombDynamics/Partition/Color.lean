module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# A Fourier expansion of monochromaticity

Every nonempty support has one distinguished site used only in the proof.
All other sites carry independent flow variables in the cyclic color group.
Primality of the number of colors is unnecessary.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Finset
open scoped Classical

variable {V : Type*} {b : ℕ}

/-- A support is a nonempty set of records, with no ordering of its sites. -/
abbrev Edge (V : Type*) := {s : Finset V // s.Nonempty}

namespace Edge

def anchor (e : Edge V) : V := e.property.choose

theorem anchor_mem (e : Edge V) : e.anchor ∈ e.val := e.property.choose_spec

def mono (e : Edge V) (c : V → ZMod b) : Prop := ∀ x ∈ e.val, c x = c e.anchor

def scaled (e : Edge V) (c : V → ZMod b) : ℝ :=
  if e.mono c then (b : ℝ) ^ (e.val.card - 1) else 0

def centered (e : Edge V) (c : V → ZMod b) : ℝ := e.scaled c - 1

theorem mono_iff (e : Edge V) (c : V → ZMod b) :
    e.mono c ↔ ∀ x ∈ e.val, ∀ y ∈ e.val, c x = c y :=
  ⟨fun h x hx y hy => (h x hx).trans (h y hy).symm,
    fun h x hx => h x hx _ e.anchor_mem⟩

theorem singleton_centered (e : Edge V) (c : V → ZMod b) (hs : e.val.card = 1) :
    e.centered c = 0 := by
  have hm : e.mono c := fun x hx => congrArg c
    (Finset.card_le_one.mp hs.le _ hx _ e.anchor_mem)
  simp [centered, scaled, hm, hs]

theorem one_centered (e : Edge V) (c : V → ZMod 1) : e.centered c = 0 := by
  have hm : e.mono c := fun _ _ => Subsingleton.elim _ _
  simp [centered, scaled, hm]

variable [DecidableEq V]

def rest (e : Edge V) := e.val.erase e.anchor

theorem rest_card (e : Edge V) : e.rest.card = e.val.card - 1 :=
  card_erase_of_mem e.anchor_mem

theorem rest_mono (e : Edge V) (c : V → ZMod b) :
    (fun i : e.rest => c i.val - c e.anchor) = 0 ↔ e.mono c := by
  constructor
  · intro h x hx
    by_cases ha : x = e.anchor
    · rw [ha]
    · exact sub_eq_zero.mp (congrFun h ⟨x, mem_erase.mpr ⟨ha, hx⟩⟩)
  · intro h
    funext i
    exact sub_eq_zero.mpr (h _ (mem_of_mem_erase i.property))

/-- A row of free variables on the non-anchor sites. -/
abbrev Row (e : Edge V) (b : ℕ) := ↥e.rest → ZMod b

/-- Extend the row by the negative of its sum at the anchor and zero elsewhere. -/
def charge (e : Edge V) (r : e.Row b) (v : V) : ZMod b :=
  ∑ i : e.rest, ((if i.val = v then r i else 0) - (if e.anchor = v then r i else 0))

@[simp] theorem charge_zero (e : Edge V) (v : V) : e.charge (0 : e.Row b) v = 0 := by
  simp [charge]

theorem charge_rest (e : Edge V) (r : e.Row b) (i : e.rest) : e.charge r i.val = r i := by
  have h := (mem_erase.mp i.property).1.symm
  simp [charge, h]

theorem charge_off (e : Edge V) (r : e.Row b) {v : V} (hv : v ∉ e.val) :
    e.charge r v = 0 := by
  have h : e.anchor ≠ v := fun h => hv (h ▸ e.anchor_mem)
  refine sum_eq_zero fun i _ => ?_
  have hi : i.val ≠ v := fun he => hv (he ▸ mem_of_mem_erase i.property)
  simp [hi, h]

variable [Fintype V]

theorem charge_sum (e : Edge V) (r : e.Row b) : ∑ v, e.charge r v = 0 := by
  unfold charge
  rw [sum_comm]
  simp [sum_sub_distrib]

theorem charge_phase (e : Edge V) (r : e.Row b) (c : V → ZMod b) :
    ∑ v, e.charge r v * c v = ∑ i : e.rest, (c i.val - c e.anchor) * r i := by
  simp only [charge, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [mul_comm (r i), mul_comm (r i)]

end Edge

variable [NeZero b]

theorem character_sum {I : Type*} (s : Finset I) (a : I → ZMod b) :
    ZMod.stdAddChar (∑ i ∈ s, a i) = ∏ i ∈ s, ZMod.stdAddChar (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- Character orthogonality for an arbitrary finite number of cyclic coordinates. -/
theorem fourier_orthogonality {I : Type*} [Fintype I] [DecidableEq I] (a : I → ZMod b) :
    (∑ x : I → ZMod b, ZMod.stdAddChar (∑ i, a i * x i)) =
      if a = 0 then (b : ℂ) ^ Fintype.card I else 0 := by
  have hs (t : ZMod b) : ∑ i, ZMod.stdAddChar (t * i) = if t = 0 then (b : ℂ) else 0 := by
    split
    · rename_i ht
      simp [ht, ZMod.card]
    · rename_i ht
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar b ht)
  simp_rw [character_sum]
  rw [← Fintype.prod_sum (fun i j => ZMod.stdAddChar (a i * j))]
  simp_rw [hs]
  split
  · rename_i h
    simp [h]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- Fourier expansion of the scaled indicator for one edge. -/
theorem Edge.scaled_fourier [DecidableEq V] [Fintype V] (e : Edge V) (c : V → ZMod b) :
    (e.scaled c : ℂ) = ∑ r : e.Row b, ZMod.stdAddChar (∑ v, e.charge r v * c v) := by
  simp_rw [e.charge_phase]
  have heq := fourier_orthogonality (fun i : e.rest => c i.val - c e.anchor)
  simp only [e.rest_mono, Fintype.card_coe, e.rest_card] at heq
  simp only [Edge.scaled, apply_ite Complex.ofReal, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_zero]
  exact heq.symm

/-- Centering deletes exactly the all-zero flow row. -/
theorem Edge.centered_fourier [DecidableEq V] [Fintype V] (e : Edge V) (c : V → ZMod b) :
    (e.centered c : ℂ) = ∑ r : e.Row b,
      if r ≠ 0 then ZMod.stdAddChar (∑ v, e.charge r v * c v) else 0 := by
  rw [Edge.centered, Complex.ofReal_sub, e.scaled_fourier, Complex.ofReal_one]
  rw [← Finset.sum_filter]
  have he : univ.filter (fun r : e.Row b => r ≠ 0) = univ.erase 0 := by ext; simp
  rw [he, sum_erase_eq_sub (mem_univ _)]
  simp

end CoulombDynamics.Partition
