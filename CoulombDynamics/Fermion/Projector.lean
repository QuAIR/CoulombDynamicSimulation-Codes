module

public import CoulombDynamics.Fermion.Density

/-!
# Occupied and conditional projections

When an electron has been detected along an occupied direction, the other
electrons cannot occupy it. The projector with this direction removed has
squared Hilbert–Schmidt norm one less than the occupied projection.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace CoulombDynamics.Fermion

variable {ι R : Type*} [Fintype ι] [Fintype R]

omit [Fintype ι] in
theorem projector_adj (u : R → ι → ℂ) : (projector u)ᴴ = projector u := by
  simp [projector, conjTranspose_sum]

theorem projector_mulVec (u : R → ι → ℂ) (v : ι → ℂ) :
    projector u *ᵥ v = occupied u v := by
  simp only [projector, Matrix.sum_mulVec, outer_mulVec, occupied]

theorem pair_projector (u : R → ι → ℂ) (v w : ι → ℂ) :
    pair v (projector u *ᵥ w) = pair (projector u *ᵥ v) w := by
  rw [pair_mulVec_adj, projector_adj]

variable [DecidableEq R]

namespace OrthonormalList

variable {u : R → ι → ℂ} (hu : OrthonormalList u)

include hu

theorem projector_on (i : R) : projector u *ᵥ u i = u i := by
  simp [projector_mulVec, occupied, hu.pair_eq]

theorem projector_idem : projector u * projector u = projector u := by
  classical
  ext j i
  change ((projector u * projector u).col i) j = (projector u).col i j
  rw [← mulVec_basis, ← mulVec_basis]
  rw [← Matrix.mulVec_mulVec, projector_mulVec u (projector u *ᵥ _), occupied]
  simp only [projector_mulVec, hu.pair_occupied]
  rfl

theorem pair_projected (v : ι → ℂ) :
    pair (projector u *ᵥ v) (projector u *ᵥ v) = pair v (projector u *ᵥ v) := by
  rw [← pair_projector, Matrix.mulVec_mulVec, hu.projector_idem]

theorem projector_hsSq : hsSq (projector u) = Fintype.card R := by
  rw [hsSq, hs_projector]
  simp [hu.projector_on, hu.pair_eq]

theorem slot_projector_slater (i : R) : slot i (projector u) (slater u) = slater u := by
  rw [slater, slot_smul, alternant_eq_sum, slot_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [slot_smul, slot_productState, Function.comp_apply, hu.projector_on]
  rw [show Function.update (u ∘ σ) i (u (σ i)) = u ∘ σ from Function.update_eq_self _ _]

end OrthonormalList

/-- Remove one occupied orbital. The zero branch carries zero statistical weight. -/
def removeOrbital (P : Matrix ι ι ℂ) (v : ι → ℂ) : Matrix ι ι ℂ :=
  open Classical in if v = 0 then 0 else P - (pair v v)⁻¹ • outer v v

theorem hsSq_outer (v : ι → ℂ) : hsSq (outer v v) = (pair v v).re ^ 2 := by
  rw [hsSq, hs_outer, outer_mulVec, pair_smul_right, pair_real v]
  simp [pow_two]

theorem hsSq_removeOrbital (P : Matrix ι ι ℂ) {v : ι → ℂ}
    (hPv : P *ᵥ v = v) (hv : v ≠ 0) :
    hsSq (removeOrbital P v) = hsSq P - 1 := by
  have h : (pair v v).re ≠ 0 := by simp [pair_self_re, hv]
  have he : hs P (outer v v) = pair v v := by
    rw [← hs_conj, hs_outer, hPv, pair_conj]
  rw [removeOrbital, ite_eq_right hv, pair_real v, ← Complex.ofReal_inv, hsSq_sub_smul,
    he, hsSq_outer]
  field_simp
  ring

theorem hsSq_removeOrbital_le (P : Matrix ι ι ℂ) (v : ι → ℂ)
    (hPv : P *ᵥ v = v) (hp : 1 ≤ hsSq P) :
    hsSq (removeOrbital P v) ≤ hsSq P - 1 := by
  by_cases hv : v = 0
  · rw [removeOrbital, ite_eq_left hv]
    simpa [hsSq, hs, pair] using sub_nonneg.mpr hp
  exact (hsSq_removeOrbital P hPv hv).le

end CoulombDynamics.Fermion
