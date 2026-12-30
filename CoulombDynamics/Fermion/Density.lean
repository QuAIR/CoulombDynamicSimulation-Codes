module

public import CoulombDynamics.Fermion.HilbertSchmidt
public import CoulombDynamics.Fermion.Variance

/-!
# One-particle density matrices

The one-particle transition density is dual to the sum over labels. The
Hilbert–Schmidt bound uses exclusion on the first entry and a resolution of
the identity on the other. Neither amplitude needs to be normalized.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace CoulombDynamics.Fermion

variable {ι κ R : Type*} [Fintype ι] [DecidableEq R]

theorem slot_sum_op (i : R) (s : Finset κ) (X : κ → Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) :
    slot i (∑ k ∈ s, X k) ψ = ∑ k ∈ s, slot i (X k) ψ := by
  ext
  simp only [slot, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  rw [Finset.sum_comm]

variable [Fintype R]

theorem liftOne_sum_op (s : Finset κ) (X : κ → Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) :
    liftOne (∑ k ∈ s, X k) ψ = ∑ k ∈ s, liftOne (X k) ψ := by
  simp only [liftOne, slot_sum_op]
  rw [Finset.sum_comm]

theorem liftOne_smul_op (X : Matrix ι ι ℂ) (c : ℂ) (ψ : (R → ι) → ℂ) :
    liftOne (c • X) ψ = c • liftOne X ψ := by
  simp [liftOne, slot_smul_op, Finset.smul_sum]

/-- Contraction against an orbital, retaining the output label as a dummy coordinate. -/
def contractions (e u : ι → ℂ) (ψ : (R → ι) → ℂ) (p : R × (R → ι)) : ℂ :=
  slot p.1 (outer e u) ψ p.2

theorem pair_contractions (e : ι → ℂ) (he : pair e e = 1) (u v : ι → ℂ)
    (ψ φ : (R → ι) → ℂ) :
    pair (contractions e u ψ) (contractions e v φ) = pair ψ (liftOne (outer u v) φ) := by
  rw [liftOne, pair_sum_right]
  unfold pair
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  change pair (slot i (outer e u) ψ) (slot i (outer e v) φ) = pair ψ (slot i (outer u v) φ)
  rw [pair_slot, outer_adj, ← slot_mul, outer_mul, he, one_smul, pair_slot, outer_adj]

variable [DecidableEq ι]

@[simp] theorem liftOne_one (ψ : (R → ι) → ℂ) :
    liftOne 1 ψ = (Fintype.card R : ℂ) • ψ := by
  funext x
  simp [liftOne, Finset.sum_apply]

theorem expansion (X : Matrix ι ι ℂ) :
    X = ∑ j, ∑ i, X i j • outer (basis i) (basis j) := by
  ext
  simp [Matrix.sum_apply]

/-- In our scalar-product convention the density is the first argument of `hs`. -/
def transition (ψ φ : (R → ι) → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => conj (pair ψ (liftOne (outer (basis i) (basis j)) φ))

/-- The one-particle density has trace equal to the particle count for normalized inputs. -/
def density (ψ : (R → ι) → ℂ) : Matrix ι ι ℂ := transition ψ ψ

theorem hs_transition (ψ φ : (R → ι) → ℂ) (X : Matrix ι ι ℂ) :
    hs (transition ψ φ) X = pair ψ (liftOne X φ) := by
  conv_rhs => rw [expansion X]
  simp only [liftOne_sum_op, liftOne_smul_op, pair_sum_right, pair_smul_right]
  simp [hs, pair, transition, mul_comm]

theorem hs_density (ψ : (R → ι) → ℂ) (X : Matrix ι ι ℂ) :
    hs (density ψ) X = pair ψ (liftOne X ψ) := hs_transition _ _ _

theorem density_trace (ψ : (R → ι) → ℂ) :
    (density ψ).trace = Fintype.card R * pair ψ ψ := by
  rw [← hs_one, ← hs_conj, hs_density, liftOne_one, pair_smul_right, map_mul, pair_conj]
  simp

theorem hs_ext {X Y : Matrix ι ι ℂ} (h : ∀ Z, hs X Z = hs Y Z) : X = Y := by
  ext i j
  have ha := h (outer (basis i) (basis j))
  rw [← hs_conj, ← hs_conj _ Y, hs_outer, hs_outer, pair_basis_left, pair_basis_left,
    mulVec_basis, mulVec_basis] at ha
  exact (starRingEnd ℂ).injective ha

/-- The occupied projection of an orthonormal list of orbitals. -/
def projector (u : R → ι → ℂ) := ∑ i, outer (u i) (u i)

omit [DecidableEq R] [DecidableEq ι] in
theorem hs_projector (u : R → ι → ℂ) (X : Matrix ι ι ℂ) :
    hs (projector u) X = ∑ i, pair (u i) (X *ᵥ u i) := by
  simp [projector, hs_sum_left, hs_outer]

theorem OrthonormalList.density_slater {u : R → ι → ℂ} (hu : OrthonormalList u) :
    density (slater u) = projector u := by
  exact hs_ext fun Z => by rw [hs_density, hs_projector, hu.slater_expectation]

theorem Alternating.col_bound {ψ φ : (R → ι) → ℂ} (h : Alternating ψ) (j : ι) :
    (pair ((transition ψ φ).col j) ((transition ψ φ).col j)).re ≤
      (pair ψ ψ).re * (pair φ (liftOne (outer (basis j) (basis j)) φ)).re := by
  let v := (transition ψ φ).col j
  let e := basis j
  have he : pair e e = 1 := by simp [e]
  have hcs := pair_cauchy (contractions e v ψ) (contractions e e φ)
  rw [pair_contractions _ he, pair_contractions _ he, pair_contractions _ he] at hcs
  have hnonneg : 0 ≤ (pair φ (liftOne (outer e e) φ)).re := by
    rw [← pair_contractions e he]
    exact pair_self_nonneg _
  have hh : pair ψ (liftOne (outer v e) φ) = pair v v := by
    rw [← hs_transition, ← hs_conj, hs_outer, mulVec_basis, pair_conj]
  rw [hh, pair_real v, Complex.norm_real, Real.norm_of_nonneg (pair_self_nonneg v)] at hcs
  have hc := hcs.trans (mul_le_mul_of_nonneg_right (h.pauli v) hnonneg)
  rw [mul_assoc, pow_two] at hc
  rcases (pair_self_nonneg v).eq_or_lt with hz | hp
  · exact hz.ge.trans (mul_nonneg (pair_self_nonneg _) hnonneg)
  exact le_of_mul_le_mul_left hc hp

/-- The transition-density Hilbert–Schmidt bound for an alternating bra. -/
theorem Alternating.transition_hsSq {ψ : (R → ι) → ℂ} (h : Alternating ψ)
    (φ : (R → ι) → ℂ) :
    hsSq (transition ψ φ) ≤ Fintype.card R * (pair ψ ψ).re * (pair φ φ).re := by
  rw [hsSq_cols]
  refine (Finset.sum_le_sum (fun j _ => h.col_bound (φ := φ) j)).trans_eq ?_
  rw [← Finset.mul_sum, ← Complex.re_sum, ← pair_sum_right, ← liftOne_sum_op,
    basis_resolution, liftOne_one, pair_smul_right]
  simp [Complex.mul_re]
  ring

theorem Alternating.density_hsSq {ψ : (R → ι) → ℂ} (h : Alternating ψ) :
    hsSq (density ψ) ≤ Fintype.card R * (pair ψ ψ).re ^ 2 := by
  rw [sq, ← mul_assoc]
  exact h.transition_hsSq ψ

theorem Alternating.depletion_hsSq {ψ : (R → ι) → ℂ} (h : Alternating ψ)
    (P : Matrix ι ι ℂ) (hP : hsSq P = Fintype.card R) :
    hsSq (density ψ - ((pair ψ ψ).re : ℂ) • P) ≤
      2 * (pair ψ ψ).re * (Fintype.card R * (pair ψ ψ).re - (pair ψ (liftOne P ψ)).re) := by
  rw [hsSq_sub_smul, hP, hs_density]
  linarith [h.density_hsSq]

end CoulombDynamics.Fermion
