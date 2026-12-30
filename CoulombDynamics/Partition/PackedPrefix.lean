module

public import CoulombDynamics.Partition.Blocks

/-!
# Compacting parallel reservations by head charges

Each group charges all of its slots at the first row or charges zero.
An inclusive prefix scan therefore knows the end of the reservation at
every row in the group. Subtracting the slot count gives its new start.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Blocks

open Execution Finset
open scoped Classical

variable {J : Type} [Fintype J] {S : ℕ} {L : J → ℕ} (B : Blocks S L) (a : J → ℕ)

def debit (i : ℕ) := ∑ j, if B.start j = i then a j else 0

def before (k : ℕ) := ∑ j, if B.start j < k then a j else 0

def base (j : J) := B.before a (B.start j)

theorem at_head (j : J) : B.debit a (B.head j).val = a j := by
  simp only [debit,head,B.start_injective.eq_iff]
  simp

theorem debit_zero (i : Fin S) (h : ∀ j, B.head j ≠ i) : B.debit a i.val = 0 := by
  refine sum_eq_zero fun j _ => ite_eq_right fun he => h j (Fin.ext he)

theorem debit_gap {i : Fin S} (h : B.gap i) : B.debit a i.val = 0 := by
  apply B.debit_zero
  rintro j rfl
  exact h j (B.head_inside j)

theorem debit_row (j : J) (q : Fin (L j)) :
    B.debit a (B.atRow j q).val = if q.val = 0 then a j else 0 := by
  split
  · rename_i h
    rw [show B.atRow j q = B.head j by exact Fin.ext (by simp [atRow,head,h])]
    exact B.at_head a j
  rename_i h
  apply B.debit_zero
  intro k hk
  have he := B.head_inside k
  rw [hk] at he
  have : k = j := B.eq_of_inside he (B.row_inside j q)
  subst k
  have hv : B.start j = B.start j + q.val := congrArg Fin.val hk
  omega

theorem debit_sum (k : ℕ) : ∑ i ∈ range k, B.debit a i = B.before a k := by
  simp only [debit]
  rw [sum_comm]
  simp [before]

theorem before_mono : Monotone (B.before a) := by
  intro i k hik
  exact sum_le_sum fun j _ => by split <;> split <;> omega

theorem before_size (k : ℕ) : B.before a k ≤ ∑ j, a j :=
  sum_le_sum fun _ _ => by split <;> omega

theorem before_all : B.before a S = ∑ j, a j := by
  exact sum_congr rfl fun j _ => ite_eq_left (B.head j).isLt

theorem before_inside {i : Fin S} {j : J} (hi : B.inside i j) :
    B.before a (i.val+1) = B.base a j + a j := by
  have hs : ∑ k, (if k = j then a k else 0) = a j := by simp
  conv_rhs => rhs; rw [← hs]
  rw [base, before, before, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold inside at hi
  by_cases hk : k = j
  · subst k
    simp [show B.start j < i.val+1 by omega]
  rw [ite_eq_right hk, add_zero]
  have ho := B.apart k j hk
  have := B.positive k
  split <;> split <;> omega

theorem end_le (j : J) : B.base a j + a j ≤ ∑ k, a k := by
  rw [← B.before_inside a (B.head_inside j)]
  exact B.before_size a _

theorem end_le_start {j k : J} (h : B.start j < B.start k) :
    B.base a j + a j ≤ B.base a k := by
  rw [← B.before_inside a (B.head_inside j)]
  exact B.before_mono a (show B.start j + 1 ≤ B.start k from h)

theorem separate {j k : J} (h : j ≠ k) :
    B.base a j + a j ≤ B.base a k ∨ B.base a k + a k ≤ B.base a j := by
  rcases lt_or_gt_of_ne (B.start_injective.ne h) with hl|hl
  · exact Or.inl (B.end_le_start a hl)
  · exact Or.inr (B.end_le_start a hl)

end CoulombDynamics.Partition.Window.Blocks
