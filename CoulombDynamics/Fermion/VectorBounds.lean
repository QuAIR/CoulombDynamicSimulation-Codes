module

public import CoulombDynamics.Fermion.TwoRecord

/-!
# Hilbert space estimates for raw amplitudes
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace CoulombDynamics.Fermion

variable {ι κ : Type*} [Fintype ι]

/-- Euclidean norm of an amplitude function. -/
def ampNorm (f : ι → ℂ) : ℝ := ‖WithLp.toLp 2 f‖

theorem ampNorm_sq (f : ι → ℂ) : ampNorm f ^ 2 = mass f := (pair_self_re _).symm

theorem ampNorm_nonneg (f : ι → ℂ) : 0 ≤ ampNorm f := norm_nonneg _

theorem ampNorm_of_mass {f : ι → ℂ} (h : mass f = 1) : ampNorm f = 1 := by
  have hn := ampNorm_nonneg f
  nlinarith [ampNorm_sq f]

theorem ampNorm_add_le (f g : ι → ℂ) : ampNorm (f + g) ≤ ampNorm f + ampNorm g := by
  simp only [ampNorm, WithLp.toLp_add]
  exact norm_add_le _ _

theorem ampNorm_sum_le (s : Finset κ) (f : κ → ι → ℂ) :
    ampNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ampNorm (f i) := by
  simp only [ampNorm, WithLp.toLp_sum]
  exact norm_sum_le _ _

@[simp] theorem ampNorm_smul (c : ℂ) (f : ι → ℂ) : ampNorm (c • f) = ‖c‖ * ampNorm f := by
  simp [ampNorm, norm_smul]

theorem mass_smul (c : ℂ) (f : ι → ℂ) : mass (c • f) = ‖c‖ ^ 2 * mass f := by
  rw [← ampNorm_sq, ampNorm_smul, mul_pow, ampNorm_sq]

theorem mass_sum_orthogonal [Fintype κ] (f : κ → ι → ℂ)
    (h : ∀ i j, i ≠ j → pair (f i) (f j) = 0) :
    mass (∑ i, f i) = ∑ i, mass (f i) := by
  simp only [mass, pair_sum_left, pair_sum_right, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_eq_single i (fun j _ hji => by rw [h j i hji, Complex.zero_re])
    (fun hni => (hni (Finset.mem_univ i)).elim)

theorem mass_norm_sum (f : ι → ℂ) : mass f = ∑ i, ‖f i‖ ^ 2 := by
  simp [mass, pair, Complex.conj_mul', ← Complex.ofReal_pow]

theorem col_bound_apply (X : Matrix ι ι ℂ) {c : ℝ} (hX : ∀ i, ampNorm (X.col i) ≤ c)
    (v : ι → ℂ) : ampNorm (X *ᵥ v) ≤ (∑ i, ‖v i‖) * c := by
  have he : X *ᵥ v = ∑ i, v i • X.col i := by
    ext
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [he, Finset.sum_mul]
  refine (ampNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [ampNorm_smul]
  exact mul_le_mul_of_nonneg_left (hX i) (norm_nonneg _)

theorem support_l1_sq (v : ι → ℂ) (s : Finset ι) (h : ∀ i, i ∉ s → v i = 0) :
    (∑ i, ‖v i‖) ^ 2 ≤ s.card * mass v := by
  have hs : ∑ i, ‖v i‖ = ∑ i ∈ s, ‖v i‖ := by
    exact (Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => by rw [h i hi, norm_zero])).symm
  rw [hs, mass_norm_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖v i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ s) (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))

theorem mass_unitary [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (v : ι → ℂ) : mass (U *ᵥ v) = mass v := by
  rw [mass, pair_mulVec_adj, Matrix.mulVec_mulVec, show Uᴴ * U = 1 from hU.1, Matrix.one_mulVec]
  rfl

theorem ampNorm_unitary [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (v : ι → ℂ) : ampNorm (U *ᵥ v) = ampNorm v := by
  apply (sq_eq_sq₀ (ampNorm_nonneg _) (ampNorm_nonneg _)).mp
  rw [ampNorm_sq, ampNorm_sq, mass_unitary hU]

theorem pair_unitary [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (v w : ι → ℂ) : pair (U *ᵥ v) (U *ᵥ w) = pair v w := by
  rw [pair_mulVec_adj, Matrix.mulVec_mulVec, show Uᴴ * U = 1 from hU.1, Matrix.one_mulVec]

theorem hsSq_mul_projector [Fintype κ] [DecidableEq κ] {u : κ → ι → ℂ}
    (hu : OrthonormalList u) (X : Matrix ι ι ℂ) :
    hsSq (X * projector u) = ∑ i, mass (X *ᵥ u i) := by
  have h : hs (X * projector u) (X * projector u) =
      hs (projector u) (Xᴴ * X * projector u) := by
    rw [hs, hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    change pair (X *ᵥ (projector u).col j) (X *ᵥ (projector u).col j) =
      pair ((projector u).col j) ((Xᴴ * X) *ᵥ (projector u).col j)
    rw [← Matrix.mulVec_mulVec, pair_mulVec_adj Xᴴ, conjTranspose_conjTranspose]
  rw [hsSq, h, hs_projector, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mulVec_mulVec, hu.projector_on, ← Matrix.mulVec_mulVec, pair_mulVec_adj,
    conjTranspose_conjTranspose]
  rfl

end CoulombDynamics.Fermion
