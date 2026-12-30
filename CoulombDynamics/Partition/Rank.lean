module

public import CoulombDynamics.Partition.Components
public import CoulombDynamics.Partition.Interpolation
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Positivity

/-!
# The color polynomial of a word

The exponent of an unrestricted count follows by coloring the quotient.
Monotonicity follows from extending a flow by zero, so no graph-theoretic
assumptions on the hyperedges or the palette are required.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Polynomial
open scoped Classical BigOperators

variable {I V : Type*} (e : I → Edge V) (S : Finset I)

theorem scaled_prod {b : ℕ} [NeZero b] (c : V → ZMod b) :
    (∏ i ∈ S, factor false (e i) c) =
      if satisfies e S c then (b : ℝ) ^ rowSize e S else 0 := by
  split
  · rename_i h
    rw [rowSize, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl (fun i hi => by simp [factor, Edge.scaled, h i hi])
  · rename_i h
    unfold satisfies at h
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    exact prod_eq_zero hi (by simp [factor, Edge.scaled, hn])

variable [DecidableEq V] [Fintype V]

/-- The rank formula before dividing by the sample-space cardinality. -/
theorem uncentered_times (b : ℕ) [NeZero b] :
    moment e S false b * (b : ℝ) ^ Fintype.card V =
      (b : ℝ) ^ (rowSize e S + Fintype.card (Class e S)) := by
  have he : (b : ℝ) ^ Fintype.card V = Fintype.card (V → ZMod b) := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow]
  rw [moment, he, mul_comm, Fintype.card_mul_expect]
  simp_rw [scaled_prod]
  rw [← Finset.sum_filter, sum_const, satisfying_count, nsmul_eq_mul, Nat.cast_pow,
    pow_add, mul_comm]

/-- Number of unconstrained degrees of freedom. -/
def cycles : ℕ := rowSize e S + (components e S).card - (sites e S).card

variable [Fintype I] [DecidableEq I]

theorem rank_nonneg : Fintype.card V ≤ rowSize e S + Fintype.card (Class e S) := by
  have h := mul_le_mul_of_nonneg_right (one_le_uncentered e S 2)
    (by positivity : 0 ≤ ((2 : ℕ) : ℝ) ^ Fintype.card V)
  rw [uncentered_times, one_mul] at h
  exact (pow_le_pow_iff_right₀ (by norm_num : 1 < ((2 : ℕ) : ℝ))).mp h

theorem sites_le : (sites e S).card ≤ rowSize e S + (components e S).card := by
  have := rank_nonneg e S
  have := class_card e S
  omega

theorem uncentered (b : ℕ) [NeZero b] :
    moment e S false b = (b : ℝ) ^ cycles e S := by
  have h : cycles e S + Fintype.card V = rowSize e S + Fintype.card (Class e S) := by
    have := class_card e S
    have := sites_le e S
    unfold cycles
    omega
  have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card V) hb)
  rw [uncentered_times, ← pow_add, h]

theorem moment_le (b : ℕ) [NeZero b] :
    moment e S true b ≤ (b : ℝ) ^ cycles e S :=
  (moment_le_uncentered e (show S ⊆ S from Subset.rfl) true b).trans_eq (uncentered e S b)

theorem cycles_mono {S T : Finset I} (h : S ⊆ T) : cycles e S ≤ cycles e T := by
  have h' := moment_le_uncentered e h false 2
  rw [uncentered, uncentered] at h'
  exact (pow_le_pow_iff_right₀ (by norm_num : 1 < ((2 : ℕ) : ℝ))).mp h'

/-- Inclusion-exclusion polynomial, indexed by the deleted occurrences. -/
def polynomial : ℝ[X] :=
  ∑ T ∈ S.powerset, C ((-1 : ℝ) ^ T.card) * X ^ cycles e (S \ T)

theorem polynomial_eval (b : ℕ) [NeZero b] :
    (polynomial e S).eval (b : ℝ) = moment e S true b := by
  rw [polynomial, eval_finsetSum]
  simp_rw [eval_mul, eval_C, eval_pow, eval_X, ← uncentered]
  unfold moment
  simp_rw [Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  refine expect_congr rfl fun c _ => ?_
  simpa [factor, Edge.centered] using
    (Finset.prod_sub (fun i => (e i).scaled c) (fun _ => (1 : ℝ)) S).symm

theorem polynomial_degree : (polynomial e S).natDegree ≤ cycles e S := by
  unfold polynomial
  refine natDegree_sum_le_of_forall_le _ _ fun T _ => (natDegree_mul_le).trans ?_
  rw [natDegree_C, zero_add, natDegree_X_pow]
  exact cycles_mono e sdiff_subset

omit [Fintype I] [DecidableEq I] in
theorem at_one (hS : S.Nonempty) : moment e S true 1 = 0 := by
  obtain ⟨i, hi⟩ := hS
  have h (c : V → ZMod 1) : (∏ j ∈ S, factor true (e j) c) = 0 :=
    prod_eq_zero hi (by simp [factor, Edge.one_centered])
  simp [moment, h]

theorem node_ne_zero {B A : ℕ} (hb : 2 ≤ B) (ha : 2 ≤ A) (j : ℕ) :
    NeZero (colorNode B A j) := by
  have hb' : 0 < B := by omega
  have ha' : 0 < A := by omega
  cases j <;> constructor <;> simp only [colorNode] <;> positivity

/-- Exact cancellation of every word below the degree cut. -/
theorem cancel {B A K : ℕ} (hb : 2 ≤ B) (ha : 2 ≤ A) (hs : S.Nonempty)
    (hk : cycles e S < K) :
    (∑ j ∈ range K, weight B A K j *
      (letI := node_ne_zero hb ha j; moment e S true (colorNode B A j))) = 0 := by
  have hP : (polynomial e S).degree < K :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (polynomial_degree e S).trans_lt hk)
  have h := extrapolate_polynomial hb ha _ hP
  have h1 : (polynomial e S).eval 1 = 0 := by
    simpa [at_one e S hs] using polynomial_eval e S 1
  rw [h1] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j _ => ?_
  let := node_ne_zero hb ha j
  rw [node, polynomial_eval]

end CoulombDynamics.Partition.ColorWord
