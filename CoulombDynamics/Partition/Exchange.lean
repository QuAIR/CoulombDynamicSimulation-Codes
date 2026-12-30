module

public import CoulombDynamics.Workspace.Routing.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Partial scatter as a difference of two stable sorts

Assign address `2*j` to the source of a move and `2*j+1` to the
destination. Reversing the low bit only reverses the order of the
two rows at a matched address. Unmatched rows are not disturbed,
even if a common address is used on all the padding.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Exchange

open Workspace.Routing

variable {k w : ℕ} {x : Rows (k+1) ℕ} {i j : Index (k+1)}

def toggle (a : ℕ) := if a % 2 = 0 then a + 1 else a - 1

@[simp] theorem toggle_even (a : ℕ) : toggle (2 * a) = 2 * a + 1 := by
  unfold toggle
  split <;> omega

@[simp] theorem toggle_odd (a : ℕ) : toggle (2 * a + 1) = 2 * a := by
  unfold toggle
  split <;> omega

@[simp] theorem toggle_twice (a : ℕ) : toggle (toggle a) = a := by
  unfold toggle
  split_ifs <;> omega

theorem toggle_ne (a : ℕ) : toggle a ≠ a := by unfold toggle; split <;> omega

theorem toggle_lt {a : ℕ} (h : a < 2^(w+1)) : toggle a < 2^(w+1) := by
  rw [pow_succ] at h ⊢
  unfold toggle
  split <;> omega

def perm (x : Rows (k+1) ℕ) : Equiv.Perm (Index (k+1)) :=
  (rank (stableKey (toggle ∘ x))).trans (rank (stableKey x)).symm

theorem position {n : ℕ} (a b : Fin n) (e : Equiv.Perm (Fin n))
    (h : ∀ j, j < a ↔ e j < b) : a = b := by
  have he : (Finset.Iio a).map e.toEmbedding = Finset.Iio b := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [Finset.mem_map]
    simp [h]
  apply Fin.ext
  rw [← Fin.card_Iio, ← Fin.card_Iio b, ← he, Finset.card_map]

theorem perm_eq (e : Equiv.Perm (Index (k+1)))
    (h : ∀ q, (toggle (x q) < toggle (x i) ∨ toggle (x q) = toggle (x i) ∧ q < i) ↔
      (x (e q) < x j ∨ x (e q) = x j ∧ e q < j)) :
    perm x i = j := by
  let f := rank (stableKey (toggle ∘ x))
  let g := rank (stableKey x)
  change g.symm (f i) = j
  rw [Equiv.symm_apply_eq]
  apply position _ _ (f.symm.trans (e.trans g))
  intro q
  obtain ⟨u,rfl⟩ := f.surjective q
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (stable_rank _).trans ((h u).trans (stable_rank _).symm)

theorem perm_unmatched (h : ∀ q, x q ≠ toggle (x i)) : perm x i = i := by
  apply perm_eq (Equiv.refl _)
  intro q
  have hq := h q
  simp only [Equiv.refl_apply]
  by_cases hi : x q = x i
  · simp [hi]
  unfold toggle at *
  split_ifs at * <;> omega

theorem perm_pair (he : x j = toggle (x i))
    (hi : ∀ q, x q = x i → q = i) (hj : ∀ q, x q = x j → q = j) :
    perm x i = j := by
  have hn : i ≠ j := by
    rintro rfl
    exact toggle_ne _ he.symm
  apply perm_eq (Equiv.swap i j)
  intro q
  by_cases hqi : q = i
  · subst q
    simp
  by_cases hqj : q = j
  · subst q
    simp only [Equiv.swap_apply_right, he, toggle_twice]
    have := toggle_ne (x i)
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hqi hqj]
  have ha : x q ≠ x i := fun h => hqi (hi _ h)
  have hb : x q ≠ x j := fun h => hqj (hj _ h)
  unfold toggle at *
  split_ifs at * <;> omega

theorem perm_pair_rev (he : x j = toggle (x i))
    (hi : ∀ q, x q = x i → q = i) (hj : ∀ q, x q = x j → q = j) :
    perm x j = i :=
  perm_pair (by rw [he, toggle_twice]) hj hi

end CoulombDynamics.Partition.Exchange
