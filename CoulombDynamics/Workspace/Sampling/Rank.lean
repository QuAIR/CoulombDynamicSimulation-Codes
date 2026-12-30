module

public import CoulombDynamics.Leaf.Recovery

/-!
# Selecting the ith largest time, with repeated samples

A candidate is the desired value precisely when its block of equal
entries straddles the requested rank. Only two population counts are
needed per candidate, independent of the time resolution.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Sampling

open Execution Leaf

def gt (x a : ℕ) : Bool := decide (x < a)
def atLeast (x a : ℕ) : Bool := decide (x ≤ a)

theorem bounded_count {a x : ℕ} {xs : List ℕ} (h : ∀ y ∈ xs, a ≥ y) (he : a ≤ x) :
    xs.countP (gt x) = 0 := by
  rw [List.countP_eq_zero]
  intro y hy
  exact by simp [gt, not_lt.mpr ((h y hy).trans he)]

theorem rank_descending (xs : List ℕ) (hs : xs.Pairwise (· ≥ ·)) (i x : ℕ) :
    (xs.countP (gt x) ≤ i ∧ i < xs.countP (atLeast x)) ↔ xs[i]? = some x := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hs
    have ih' := ih ht
    rcases lt_trichotomy a x with hx|rfl|hx
    · have hall (y : ℕ) (hy : y ∈ a :: xs) : y < x := by
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx
        exact (hh _ hy).trans_lt hx
      have he : (a::xs).countP (atLeast x) = 0 := List.countP_eq_zero.mpr
        (fun y hy => by simp [atLeast,not_le.mpr (hall _ hy)])
      rw [he]
      simp only [Nat.not_lt_zero, and_false, false_iff]
      exact fun h => (lt_irrefl x) (hall x (List.mem_of_getElem? h))
    · have he := bounded_count hh le_rfl
      cases i with
      | zero => simp [he,show gt a a = false by simp [gt],
          show atLeast a a = true by simp [atLeast]]
      | succ i =>
        rw [List.getElem?_cons_succ, ← ih' i, List.countP_cons, List.countP_cons]
        simp [he,show gt a a = false by simp [gt],show atLeast a a = true by simp [atLeast]]
    · have he : gt x a = true := by simp [gt,hx]
      have hf : atLeast x a = true := by simp [atLeast,hx.le]
      cases i with
      | zero => simp [List.countP_cons,he,hx.ne']
      | succ i => simp [he,hf,ih' i]

theorem rank_sort (xs : List ℕ) (i x : ℕ) :
    (xs.countP (gt x) ≤ i ∧ i < xs.countP (atLeast x)) ↔
      (Grid.sortTimes xs)[i]? = some x := by
  rw [← rank_descending _ (Grid.sort_descending xs)]
  rw [(Grid.sort_perm xs).countP_eq, (Grid.sort_perm xs).countP_eq]

theorem count_take {n : ℕ} (p : ℕ → Bool) (x : Fin n → ℕ) (k : ℕ) :
    ((List.ofFn x).take k).countP p =
      ∑ i : Fin n, if i.val < k ∧ p (x i) = true then 1 else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.ofFn_succ, List.take_succ_cons,List.countP_cons,
        ih (fun i => x i.succ) k,Fin.sum_univ_succ]
      simp [add_comm]

end CoulombDynamics.Workspace.Sampling
