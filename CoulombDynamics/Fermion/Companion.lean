module

public import CoulombDynamics.Fermion.OrbitalResponse

/-!
# An observable between occupied and empty orbitals

Each active orbital has an empty companion with disjoint momentum support.
The difference of the two quadrature projections has norm at most one,
takes the occupied orbital into its companion with phase `-i`, and has
zero diagonal expectation on every freely rotated determinant.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator
open CoulombDynamics.Model (Record Parameters)

namespace CoulombDynamics.Fermion

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

omit [DecidableEq ι] in
theorem projection_difference_mass {u v : R → ι → ℂ} (hu : OrthonormalList u)
    (hv : OrthonormalList v) (f : ι → ℂ) :
    mass ((projector u - projector v) *ᵥ f) ≤ mass f := by
  have hp := pair_self_nonneg (f - projector u *ᵥ f - projector v *ᵥ f)
  change (pair _ _).re ≤ (pair _ _).re
  rw [Matrix.sub_mulVec]
  have h₁ := pair_projector u f f
  have h₂ := pair_projector v f f
  simp only [pair_sub_left, pair_sub_right, hu.pair_projected, hv.pair_projected,
    h₁, h₂, Complex.sub_re] at hp ⊢
  linarith

theorem projection_difference_norm {u v : R → ι → ℂ} (hu : OrthonormalList u)
    (hv : OrthonormalList v) :
    ‖projector u - projector v‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have h := projection_difference_mass hu hv (WithLp.ofLp x)
  rw [← ampNorm_sq, ← ampNorm_sq] at h
  exact h

variable {n m g k : ℕ}

/-- A list of occupied orbitals and an injection selecting the active ones.
Each empty companion has support disjoint from every occupied orbital. -/
structure Companions (n m g k : ℕ) where
  occ : Fin n → Record m g → ℂ
  emp : Fin k → Record m g → ℂ
  index : Fin k ↪ Fin n
  normalized : OrthonormalList occ
  empty_normalized : OrthonormalList emp
  separated : ∀ i j x, occ i x = 0 ∨ emp j x = 0

def halfRoot : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem halfRoot_square : conj halfRoot * halfRoot = (2 : ℂ)⁻¹ := by
  simp only [halfRoot, map_inv₀, Complex.conj_ofReal, ← sq, inv_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]

namespace Companions

variable (D : Companions n m g k)

def active (i : Fin k) := D.occ (D.index i)

def mix (z : ℂ) (i : Fin k) := halfRoot • (D.active i + z • D.emp i)

def observable : OrbOp m g :=
  projector (D.mix (-Complex.I)) - projector (D.mix Complex.I)

def companion (i : Fin n) := ∑ j : Fin k, if D.index j = i then D.emp j else 0

theorem companion_active (a : Fin k) : D.companion (D.index a) = D.emp a := by
  simp [companion, D.index.injective.eq_iff]

theorem companion_idle {i : Fin n} (hi : ∀ a, D.index a ≠ i) : D.companion i = 0 := by
  simp [companion, hi]

theorem disjoint_pair (i : Fin n) (a : Fin k) : pair (D.occ i) (D.emp a) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases D.separated i a x with h | h <;> simp [h]

theorem disjoint_pair' (a : Fin k) (i : Fin n) : pair (D.emp a) (D.occ i) = 0 := by
  rw [← pair_conj, D.disjoint_pair, map_zero]

theorem mix_orthonormal {z : ℂ} (hz : conj z * z = 1) : OrthonormalList (D.mix z) := by
  unfold OrthonormalList
  ext a b
  simp only [gram_apply, mix, active, pair_smul_left, pair_smul_right,
    pair_add_left, pair_add_right, D.disjoint_pair, D.disjoint_pair', D.normalized.pair_eq,
    D.empty_normalized.pair_eq, D.index.injective.eq_iff, Matrix.one_apply]
  by_cases h : a = b
  · simp only [h, ite_true, mul_zero, add_zero, zero_add, mul_one]
    linear_combination halfRoot * conj halfRoot * hz + 2 * halfRoot_square
  simp [h]

theorem mix_minus : OrthonormalList (D.mix (-Complex.I)) :=
  D.mix_orthonormal (by simp)

theorem mix_plus : OrthonormalList (D.mix Complex.I) :=
  D.mix_orthonormal (by simp)

theorem observable_hermitian : D.observable.IsHermitian := by
  rw [IsHermitian, observable, conjTranspose_sub, projector_adj, projector_adj]

theorem observable_norm : ‖D.observable‖ ≤ 1 :=
  projection_difference_norm D.mix_minus D.mix_plus

theorem mix_on (z : ℂ) (i : Fin n) :
    projector (D.mix z) *ᵥ D.occ i =
      ∑ a : Fin k, if D.index a = i then
        (2 : ℂ)⁻¹ • (D.active a + z • D.emp a) else 0 := by
  rw [projector_mulVec, occupied]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : pair (D.mix z a) (D.occ i) =
      conj halfRoot * if D.index a = i then 1 else 0 := by
    simp [mix, active, pair_smul_left, pair_add_left, D.disjoint_pair', D.normalized.pair_eq]
  rw [h]
  split
  · rw [mul_one, mix, smul_smul, halfRoot_square]
  simp

theorem observable_on (i : Fin n) :
    D.observable *ᵥ D.occ i = (-Complex.I) • D.companion i := by
  rw [observable, Matrix.sub_mulVec, D.mix_on, D.mix_on, companion, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · ext
    simp
    ring
  simp

theorem free_orthogonal (p : Parameters) (t : ℝ) (i : Fin n) (a : Fin k) :
    pair (D.emp a) (rotation p t *ᵥ D.occ i) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases D.separated i a x with h | h <;> simp [rotation_vec, h]

theorem free_mix (p : Parameters) (t : ℝ) (i : Fin n) (z : ℂ) :
    pair (rotation p t *ᵥ D.occ i) (projector (D.mix z) *ᵥ (rotation p t *ᵥ D.occ i)) =
      pair (rotation p t *ᵥ D.occ i) (projector (D.mix 0) *ᵥ (rotation p t *ᵥ D.occ i)) := by
  have hz (a : Fin k) : pair (rotation p t *ᵥ D.occ i) (D.emp a) = 0 := by
    rw [← pair_conj, D.free_orthogonal, map_zero]
  simp only [projector_mulVec, occupied, pair_sum_right, pair_smul_right, mix,
    pair_smul_left, pair_add_left, pair_add_right, D.free_orthogonal, hz, mul_zero, add_zero]

theorem free_mean_zero (p : Parameters) (t : ℝ) :
    pair (slater D.occ) (liftOne (rotateOp p t D.observable) (slater D.occ)) = 0 := by
  rw [D.normalized.slater_expectation]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [rotateOp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pair_mulVec_adj,
    rotation_star, neg_neg, observable, Matrix.sub_mulVec, pair_sub_right,
    D.free_mix p t i (-Complex.I), D.free_mix p t i Complex.I, sub_self]

theorem mean_zero : pair (slater D.occ) (liftOne D.observable (slater D.occ)) = 0 := by
  rw [D.normalized.slater_expectation]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [D.observable_on, pair_smul_right, companion, pair_sum_right]
  suffices ∑ j : Fin k, pair (D.occ i) (if D.index j = i then D.emp j else 0) = 0 by
    rw [this, mul_zero]
  exact Finset.sum_eq_zero fun j _ => by split <;> simp [D.disjoint_pair]

end Companions

end CoulombDynamics.Fermion
