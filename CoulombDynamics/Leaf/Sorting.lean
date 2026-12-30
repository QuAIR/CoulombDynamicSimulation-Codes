module

public import CoulombDynamics.Frame.Budget

/-!
# Counting repeated time indices

The sampling distribution is uniform on a Cartesian power. Grouping by
the number of occurrences of the last cell gives a binomial convolution,
with no assumption that times are distinct.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


namespace Grid

variable {A : Type*} [AddCommMonoid A]

/-- Unnormalized expectation over independent grid points. -/
def draw (N : ℕ) : ℕ → (List ℕ → A) → A
  | 0, f => f []
  | k+1, f => ∑ x ∈ Finset.range N, draw N k (fun xs => f (x :: xs))

def sample {N k : ℕ} (u : Fin k → Fin N) := List.ofFn fun i => (u i).val

theorem draw_eq (N k : ℕ) (f : List ℕ → A) :
    draw N k f = ∑ u : Fin k → Fin N, f (sample u) := by
  induction k generalizing f with
  | zero => simp [draw, sample]
  | succ k ih =>
    rw [draw, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin N)),
      Fintype.sum_prod_type]
    simp_rw [ih]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro xs _
    simp [sample, List.ofFn_succ, Fin.consEquiv_apply]

theorem draw_congr (N k : ℕ) {f g : List ℕ → A}
    (h : ∀ xs, (∀ x ∈ xs, x < N) → f xs = g xs) : draw N k f = draw N k g := by
  rw [draw_eq, draw_eq]
  apply Finset.sum_congr rfl
  intro u _
  apply h
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact (u i).isLt


theorem pascal_sum (k : ℕ) (f : ℕ → A) :
    (∑ i ∈ Finset.range (k+1+1), (k+1).choose i • f i) =
      (∑ i ∈ Finset.range (k+1), k.choose i • f i) +
      (∑ i ∈ Finset.range (k+1), k.choose i • f (i+1)) := by
  have h : (∑ i ∈ Finset.range (k+1), k.choose i • f i) =
      (∑ i ∈ Finset.range (k+1), k.choose (i+1) • f (i+1)) + f 0 := by
    have h := Finset.sum_range_succ' (fun i => k.choose i • f i) (k+1)
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : k < k+1),
      zero_smul, add_zero, Nat.choose_zero_right, one_smul] at h
    exact h
  rw [Finset.sum_range_succ', h, Nat.choose_zero_right, one_smul]
  simp only [Nat.choose_succ_succ, add_smul, Finset.sum_add_distrib]
  abel

/-- Exact binomial law at the last grid cell for any permutation-invariant
integrand. The case of an empty earlier grid is included. -/
theorem draw_succ (N k : ℕ) (f : List ℕ → A)
    (hf : ∀ xs ys, xs.Perm ys → f xs = f ys) :
    draw (N+1) k f = ∑ i ∈ Finset.range (k+1),
      k.choose i • draw N (k-i) (fun xs => f (List.replicate i N ++ xs)) := by
  induction k generalizing f with
  | zero => simp [draw]
  | succ k ih =>
    have aux (x : ℕ) := ih (fun xs => f (x :: xs))
      (fun xs ys h => hf _ _ (h.cons _))
    rw [draw, Finset.sum_range_succ, pascal_sum]
    simp_rw [aux]
    rw [Finset.sum_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show k+1-i = (k-i)+1 by omega, draw, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      apply draw_congr
      intro xs _
      exact hf _ _ List.perm_middle.symm
    · apply Finset.sum_congr rfl
      intro i _
      rw [Nat.succ_sub_succ_eq_sub, List.replicate_succ]
      rfl

/-- The time list is sorted from latest to earliest in matrix order. -/
def sortTimes (xs : List ℕ) := xs.mergeSort (fun x y => decide (x ≥ y))

theorem sort_perm (xs : List ℕ) : (sortTimes xs).Perm xs := List.mergeSort_perm _ _

theorem sort_descending (xs : List ℕ) : List.Pairwise (· ≥ ·) (sortTimes xs) :=
  List.pairwise_mergeSort' (· ≥ ·) xs

theorem sort_congr {xs ys : List ℕ} (h : xs.Perm ys) : sortTimes xs = sortTimes ys :=
  ((sort_perm xs).trans (h.trans (sort_perm ys).symm)).eq_of_pairwise'
    (sort_descending _) (sort_descending _)

theorem sort_last (i N : ℕ) (xs : List ℕ) (hx : ∀ x ∈ xs, x < N) :
    sortTimes (List.replicate i N ++ xs) = List.replicate i N ++ sortTimes xs := by
  apply ((sort_perm _).trans ((sort_perm xs).symm.append_left _)).eq_of_pairwise'
    (sort_descending _)
  refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl),
    sort_descending _, ?_⟩
  intro a ha b hb
  have he : a = N := (List.mem_replicate.mp ha).2
  rw [he]
  exact (hx _ ((sort_perm xs).mem_iff.mp hb)).le

variable {M : Type*} [Semiring M]

def word (G : ℕ → M) (xs : List ℕ) : M := ((sortTimes xs).map G).prod

def wordSum (G : ℕ → M) (N k : ℕ) := draw N k (word G)

theorem wordSum_eq (G : ℕ → M) (N k : ℕ) :
    wordSum G N k = ∑ u : Fin k → Fin N, word G (sample u) := draw_eq _ _ _

@[simp] theorem wordSum_zero (G : ℕ → M) (N : ℕ) : wordSum G N 0 = 1 := by
  simp [wordSum, draw, word, sortTimes]

theorem wordSum_succ (G : ℕ → M) (N k : ℕ) :
    wordSum G (N+1) k = ∑ i ∈ Finset.range (k+1),
      k.choose i • ((G N)^i * wordSum G N (k-i)) := by
  rw [wordSum, draw_succ _ _ _ (fun _ _ h => by simp only [word, sort_congr h])]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [wordSum_eq, draw_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hu : ∀ x ∈ sample u, x < N := by
    intro x hx
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
    exact (u a).isLt
  simp [word, sort_last _ _ _ hu, List.prod_replicate]

end Grid
end CoulombDynamics.Leaf
