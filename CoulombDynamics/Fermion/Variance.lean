module

public import CoulombDynamics.Fermion.Substitution

/-!
# Variance of a one-body observable in a determinant

Only the singly excited configurations contribute to the centered observable.
Their orthogonality gives a sum of squared norms, with no loss from a triangle
inequality over the occupied orbitals.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace CoulombDynamics.Fermion

variable {ι R : Type*} [Fintype R] [DecidableEq R] [Fintype ι]

/-- Replace orbital `i` by the unoccupied part of `y`. -/
def excited (u : R → ι → ℂ) (i : R) (y : ι → ℂ) :=
  slater (Function.update u i (vacant u y))

namespace OrthonormalList

variable {u : R → ι → ℂ} (hu : OrthonormalList u)

include hu

theorem excited_orthogonal {i j : R} (hij : i ≠ j) (x y : ι → ℂ) :
    pair (excited u i x) (excited u j y) = 0 := by
  rw [excited, excited, pair_slater]
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro k
  by_cases hk : k = i
  · simp [hk, Function.update_of_ne hij, hu.vacant_pair]
  simp [Function.update_of_ne hij, hu.pair_eq, hk]

theorem excited_diagonal (i : R) (x y : ι → ℂ) :
    pair (excited u i x) (excited u i y) = pair (vacant u x) (vacant u y) := by
  rw [excited, excited, pair_slater]
  let a := pair (vacant u x) (vacant u y)
  have h : gram (Function.update u i (vacant u x)) (Function.update u i (vacant u y)) =
      diagonal (fun k => if k = i then a else 1) := by
    ext j k
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [hj, hk, diagonal_apply, hu.pair_vacant, hu.vacant_pair,
        hu.pair_eq, a]
    grind
  rw [h, Matrix.det_diagonal]
  simp [a]

theorem excited_overlap (i j : R) (x y : ι → ℂ) :
    pair (excited u i x) (excited u j y) =
      if i = j then pair (vacant u x) (vacant u y) else 0 := by
  split
  · subst j
    exact hu.excited_diagonal _ _ _
  · exact hu.excited_orthogonal ‹_› _ _

theorem centered_slater (X : Matrix ι ι ℂ) :
    liftOne X (slater u) - pair (slater u) (liftOne X (slater u)) • slater u =
      ∑ i, excited u i (X *ᵥ u i) := by
  rw [hu.slater_expectation, liftOne_slater, Finset.sum_smul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slater_substitute, add_sub_cancel_left, excited]

/-- Variance identity in mixed form. It also applies to non-Hermitian test matrices. -/
theorem centered_pair (X Y : Matrix ι ι ℂ) :
    pair (liftOne X (slater u) - pair (slater u) (liftOne X (slater u)) • slater u)
         (liftOne Y (slater u) - pair (slater u) (liftOne Y (slater u)) • slater u) =
      ∑ i, pair (vacant u (X *ᵥ u i)) (vacant u (Y *ᵥ u i)) := by
  rw [hu.centered_slater, hu.centered_slater, pair_sum_left]
  simp [pair_sum_right, hu.excited_overlap]

variable [DecidableEq ι]

/-- Variance of the sum of a one-body contraction is at most the particle count. -/
theorem slater_variance (X : Matrix ι ι ℂ) (hX : ‖X‖ ≤ 1) :
    ‖WithLp.toLp 2
      (liftOne X (slater u) - pair (slater u) (liftOne X (slater u)) • slater u)‖ ^ 2
      ≤ Fintype.card R := by
  rw [← pair_self_re, hu.centered_pair, Complex.re_sum]
  calc
    _ ≤ ∑ _ : R, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => (hu.vacant_norm_le _).trans ?_
      have hs : (pair (u i) (u i)).re = 1 := by simp [hu.pair_eq]
      rw [pair_self_re] at hs ⊢
      have hb := (Matrix.l2_opNorm_mulVec X (u i)).trans
        (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
      rw [one_mul] at hb
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq hs
    _ = _ := by simp

theorem slater_second_moment (X : Matrix ι ι ℂ) (hX : ‖X‖ ≤ 1)
    (hz : pair (slater u) (liftOne X (slater u)) = 0) :
    ‖WithLp.toLp 2 (liftOne X (slater u))‖ ^ 2 ≤ Fintype.card R := by
  simpa [hz] using hu.slater_variance X hX

end OrthonormalList

end CoulombDynamics.Fermion
