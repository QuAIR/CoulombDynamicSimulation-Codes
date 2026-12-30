module

public import CoulombDynamics.Leaf.Interpolation

/-!
# Norm and coefficient budgets for the finite time grid

Matrix products are ordered even when scalar majorants commute. All
bounds include a zero-dimensional data register.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

namespace Grid

theorem coefficient_add (k : ℕ) (s t : ℝ) :
    coefficient k (s+t) = ∑ i ∈ Finset.range (k+1), coefficient i s * coefficient (k-i) t := by
  rw [coefficient, add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hc : (k.choose i : ℝ) * i.factorial * (k-i).factorial = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  unfold coefficient
  field_simp
  rw [← hc]
  ring

theorem geometric_total (p : ℕ) : (∑ k ∈ Finset.range p, ((1:ℝ)/2)^k) + 2 * (1/2)^p = 2 := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem geometric_bound (p : ℕ) : ∑ k ∈ Finset.range p, ((1:ℝ)/2)^k ≤ 2 := by
  linarith [geometric_total p, show 0 ≤ ((1:ℝ)/2)^p by positivity]

theorem coefficient_budget {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (p : ℕ) :
    ∑ k ∈ Finset.range p, coefficient k a ≤ 2 := by
  apply le_trans _ (geometric_bound p)
  exact Finset.sum_le_sum fun k _ =>
    (coefficient_le _ ha).trans (pow_le_pow_left₀ ha ha' _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ℕ → Matrix ι ι ℂ}
  {A h s : ℝ} {N : ℕ}

theorem list_bound (ha : 0 ≤ A) (xs : List ℕ) (hG : ∀ i ∈ xs, ‖G i‖ ≤ A) :
    ‖(xs.map G).prod‖ ≤ A^xs.length := by
  induction xs with
  | nil => simpa using unitary_norm_le (one_mem (unitaryGroup ι ℂ))
  | cons i xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (hG i List.mem_cons_self)
      (ih fun j hj => hG j (List.mem_cons_of_mem _ hj)) (norm_nonneg _) ha)

theorem pow_bound (ha : 0 ≤ A) {X : Matrix ι ι ℂ} (hx : ‖X‖ ≤ A) (i : ℕ) :
    ‖X^i‖ ≤ A^i := by
  induction i with
  | zero => simpa using unitary_norm_le (one_mem (unitaryGroup ι ℂ))
  | succ i ih =>
    rw [pow_succ', pow_succ' A]
    exact (norm_mul_le _ _).trans (mul_le_mul hx ih (norm_nonneg _) ha)

theorem sample_bound (ha : 0 ≤ A) (hG : ∀ i < N, ‖G i‖ ≤ A)
    {k : ℕ} (u : Fin k → Fin N) : ‖word G (sample u)‖ ≤ A^k := by
  have h : ∀ i ∈ sortTimes (sample u), ‖G i‖ ≤ A := by
    intro i hi
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp ((sort_perm _).mem_iff.mp hi)
    exact hG _ (u a).isLt
  simpa [word, sortTimes, sample] using list_bound ha _ h

theorem term_bound (hh : 0 ≤ h) (ha : 0 ≤ A) (hG : ∀ i < N, ‖G i‖ ≤ A) (k : ℕ) :
    ‖term G h N k‖ ≤ coefficient k (A * (N * h)) := by
  rw [term, wordSum_eq, norm_smul, Real.norm_of_nonneg (coefficient_nonnegative k hh)]
  apply le_trans (b := coefficient k h * (∑ _ : Fin k → Fin N, A^k))
  · apply mul_le_mul_of_nonneg_left _ (coefficient_nonnegative _ hh)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => sample_bound ha hG u)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, coefficient, mul_pow]
    exact le_of_eq (by ring)

theorem cell_bound (hs : 0 ≤ s) (hh : 0 ≤ h) (ha : 0 ≤ A)
    (hG : ∀ i ≤ N, ‖G i‖ ≤ A) (k : ℕ) :
    ‖cell G h N k s‖ ≤ coefficient k (A * (N*h+s)) := by
  have hn : ∀ i < N, ‖G i‖ ≤ A := fun i hi => hG i hi.le
  rw [cell, add_comm (N*h : ℝ), mul_add, coefficient_add]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_of_nonneg (coefficient_nonnegative i hs)]
  apply (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul (pow_bound ha (hG N le_rfl) i) (term_bound hh ha hn (k-i))
      (norm_nonneg _) (by positivity))) (coefficient_nonnegative i hs)).trans_eq
  unfold coefficient
  rw [mul_pow]
  ring

theorem cell_small (hs : 0 ≤ s) (hh : 0 ≤ h) (ha : 0 ≤ A)
    (hG : ∀ i ≤ N, ‖G i‖ ≤ A) (ht : A * (N*h+s) ≤ 1/2) (k : ℕ) :
    ‖cell G h N k s‖ ≤ (1/2:ℝ)^k :=
  (cell_bound hs hh ha hG k).trans ((coefficient_le k (by positivity)).trans
    (pow_le_pow_left₀ (by positivity) ht _))

end Grid
end CoulombDynamics.Leaf
