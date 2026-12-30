module

public import CoulombDynamics.Workspace.Borrow.Meter
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.OfFn

/-!
# Stable compact lists for streams of classical records

A block has the same number of rows as the window. Its static payloads
are selected by the original immutable controls. Thus concatenating its
selected lists defines the compact order independently of the circuit.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution

variable {X Y I : Type} {n m w : ℕ} [Fintype X] [DecidableEq X]

def selected (s : Fin n → Routing.Guard X m) (x : Bits X) :=
  (List.finRange n).filter fun i => (s i).bit x == 1

theorem selected_sorted (s : Fin n → Routing.Guard X m) (x : Bits X) :
    (selected s x).Pairwise (· < ·) :=
  (List.sortedLT_finRange n).pairwise.filter _

@[simp] theorem mem_selected (s : Fin n → Routing.Guard X m) (x : Bits X) (i : Fin n) :
    i ∈ selected s x ↔ (s i).bit x = 1 := by simp [selected]

theorem load_le (s : Fin n → Routing.Guard X m) (x : Bits X) :
    Routing.loadOf s x ≤ n := by simpa using Routing.loadOf_le s x

theorem selected_stable {s : Fin n → Routing.Guard X m} {x : Bits X}
    {π : Equiv.Perm (Fin n)} (h : Routing.Stable s x π) :
    selected s x = List.ofFn (fun i : Fin (Routing.loadOf s x) =>
      π (Fin.castLE (load_le s x) i)) := by
  apply (selected_sorted s x).eq_of_mem_iff
  · rw [List.pairwise_ofFn]
    exact fun i j hij => h.ordered hij (iff_of_true i.isLt j.isLt)
  intro a
  rw [mem_selected,List.mem_ofFn]
  constructor
  · intro ha
    obtain ⟨i,rfl⟩ := π.surjective a
    exact ⟨⟨i.val,(h.selected i).mp ha⟩,rfl⟩
  rintro ⟨i,rfl⟩
  exact (h.selected _).mpr i.isLt

theorem selected_length (s : Fin n → Routing.Guard X m) (x : Bits X) :
    (selected s x).length = Routing.loadOf s x := by
  obtain ⟨π,hπ,_⟩ := Routing.partition_moves n Unit s (Nat.lt_two_pow_self) x
  rw [selected_stable hπ,List.length_ofFn]

structure Block (n : ℕ) (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) (Y : Type) where
  test : Fin n → Routing.Guard X m
  item : Fin n → Y

namespace Block

def chosen (x : Bits X) (b : Block n X m Y) : List Y :=
  (selected b.test x).map b.item

def collect (x : Bits X) (l : List (Block n X m Y)) := l.flatMap (chosen x)

@[simp] theorem length_chosen (x : Bits X) (b : Block n X m Y) :
    (chosen x b).length = Routing.loadOf b.test x := by simp [chosen,selected_length]

theorem chosen_at (b : Block n X m Y) (x : Bits X) {π : Equiv.Perm (Fin n)}
    (h : Routing.Stable b.test x π) {i : Fin n} (hi : i.val < (chosen x b).length) :
    (chosen x b)[i.val] = b.item (π i) := by
  simp [chosen,selected_stable h]

def testAt (l : List (Block n X m Y)) (i : Fin l.length × Fin n) :=
  (l.get i.1).test i.2

theorem collect_count (x : Bits X) (l : List (Block n X m Y)) :
    Routing.loadOf (testAt l) x = (collect x l).length := by
  unfold Routing.loadOf
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin l.length, Routing.loadOf (l.get i).test x) = _
  rw [← List.sum_ofFn]
  have he : List.ofFn (fun i : Fin l.length => Routing.loadOf (l.get i).test x) =
      l.map (fun b => (chosen x b).length) := by
    simp only [length_chosen]
    change List.ofFn ((fun b : Block n X m Y => Routing.loadOf b.test x) ∘ l.get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [he,collect,List.length_flatMap]

end Block

def tableRows (n : ℕ) (d : Y → Bits I) (l : List Y) (i : Fin n) : Bits I :=
  if hi : i.val < l.length then d l[i.val] else 0

theorem table_empty (n : ℕ) (d : Y → Bits I) : tableRows n d [] = 0 := by
  funext i
  simp [tableRows]

end CoulombDynamics.Workspace.Borrow
