module

public import CoulombDynamics.Fermion.ResponseBounds

/-!
# Conditional reference density

The conditional ideal density is the projector with one direction removed,
multiplied by the branch probability. The same reference works on a depleted
input after projecting the measured orbital into the occupied subspace.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate

namespace CoulombDynamics.Fermion

variable {ι R : Type*} [Fintype ι] [Fintype R] [DecidableEq R]

theorem Alternating.remove_missing {ψ : (R → ι) → ℂ} (h : Alternating ψ)
    (j : R) (P : Matrix ι ι ℂ) (v : ι → ℂ) :
    missing (removeOrbital P v) (condition j v ψ) = missing P (condition j v ψ) := by
  by_cases hv : v = 0
  · simp [hv, missing]
  have he (i : Remaining j) (c : ℂ) : slot i (P - c • outer v v) (condition j v ψ) =
      slot i P (condition j v ψ) := by
    have hh : ∀ (Y : Matrix ι ι ℂ) (f : (Remaining j → ι) → ℂ),
        slot i (P - Y) f = slot i P f - slot i Y f := by
      intro Y f
      ext
      simp [slot, sub_mul, Finset.sum_sub_distrib]
    rw [hh, slot_smul_op, h.condition_exclusion, smul_zero, sub_zero]
  simp only [removeOrbital, ite_eq_right hv, missing_sum, he]

theorem OrthonormalList.removed_bound {u : R → ι → ℂ} (hu : OrthonormalList u)
    (j : R) (v : ι → ℂ) :
    hsSq (removeOrbital (projector u) (projector u *ᵥ v)) ≤ Fintype.card (Remaining j) := by
  have hcard : (Fintype.card (Remaining j) : ℝ) + 1 = Fintype.card R := by
    exact_mod_cast remaining_card j
  have hp : 1 ≤ hsSq (projector u) := by
    rw [hu.projector_hsSq, ← hcard]
    exact le_add_of_nonneg_left (by positivity)
  have hv : projector u *ᵥ projector u *ᵥ v = projector u *ᵥ v := by
    rw [Matrix.mulVec_mulVec, hu.projector_idem]
  exact (hsSq_removeOrbital_le _ _ hv hp).trans_eq (by
    rw [hu.projector_hsSq, ← hcard, add_sub_cancel_right])

theorem OrthonormalList.condition_slater {u : R → ι → ℂ} (hu : OrthonormalList u)
    (j : R) (v : ι → ℂ) :
    condition j (projector u *ᵥ v) (slater u) = condition j v (slater u) := by
  simpa only [hu.slot_projector_slater, projector_adj] using
    (condition_slot j v (projector u) (slater u)).symm

theorem OrthonormalList.conditional_missing_zero {u : R → ι → ℂ} (hu : OrthonormalList u)
    (j : R) (v : ι → ℂ) : missing (projector u) (condition j v (slater u)) = 0 := by
  simp only [hu.missing_eq, miss, ← condition_slot_ne, hu.slot_projector_slater,
    sub_self, mass_zero, Finset.sum_const_zero]

variable [DecidableEq ι]

theorem OrthonormalList.conditional_mass {u : R → ι → ℂ} (hu : OrthonormalList u)
    (j : R) (v : ι → ℂ) :
    (Fintype.card R : ℝ) * mass (condition j v (slater u)) =
      mass (projector u *ᵥ v) := by
  have hφ := slater_alternating u
  have h := hφ.pair_liftOne_eq hφ (outer v v) j
  rw [← hs_density, hu.density_slater, hs_outer_right, projector_adj, ← pair_condition] at h
  unfold mass
  rw [hu.pair_projected, h]
  simp

theorem Alternating.projected_mass_le {u : R → ι → ℂ} (hu : OrthonormalList u)
    {ψ : (R → ι) → ℂ} (h : Alternating ψ) (hψ : mass ψ = 1) (j : R) (v : ι → ℂ) :
    mass (condition j (projector u *ᵥ v) ψ) ≤ mass (condition j v (slater u)) := by
  have hn : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  apply le_of_mul_le_mul_left _ hn
  rw [hu.conditional_mass]
  have hp := h.pauli (projector u *ᵥ v)
  unfold mass at *
  rw [h.pair_liftOne_eq h _ j, ← pair_condition, hψ, mul_one] at hp
  simpa using hp

theorem card_twice_remaining (j : R) (i : Remaining j) :
    (Fintype.card R : ℝ) ≤ 2 * (Fintype.card (Remaining j) : ℝ) := by
  have hc : (Fintype.card (Remaining j) : ℝ) + 1 = Fintype.card R := by
    exact_mod_cast remaining_card j
  have hp : (1 : ℝ) ≤ Fintype.card (Remaining j) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  linarith

omit [DecidableEq ι] in
theorem conditional_test_hsSq (j : R) (i : Remaining j) {X : Matrix ι ι ℂ}
    {r : ℝ} (hX : hsSq X ≤ Fintype.card R * r ^ 2) :
    hsSq X ≤ Fintype.card (Remaining j) * (Real.sqrt 2 * r) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact hX.trans ((mul_le_mul_of_nonneg_right (card_twice_remaining j i) (sq_nonneg r)).trans_eq
    (by ring))

omit [DecidableEq ι] in
theorem conditional_reference_bound (j : R) (i : Remaining j)
    {X P : Matrix ι ι ℂ} (hP : hsSq P ≤ Fintype.card (Remaining j))
    {r : ℝ} (hr : 0 ≤ r) (hX : hsSq X ≤ Fintype.card R * r ^ 2) :
    ‖hs P X / Fintype.card (Remaining j)‖ ≤ Real.sqrt 2 * r := by
  have hn : (0 : ℝ) < Fintype.card (Remaining j) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn]
  apply le_of_sq_le_sq _ (by positivity)
  have h := (hs_cauchy P X).trans
    (mul_le_mul hP (conditional_test_hsSq j i hX) (hsSq_nonneg _) hn.le)
  exact h.trans_eq (by ring)

theorem Alternating.condition_reference {u : R → ι → ℂ} (hu : OrthonormalList u)
    {ψ : (R → ι) → ℂ} (ha : Alternating ψ) (j : R) (i : Remaining j)
    (v : ι → ℂ) {X : Matrix ι ι ℂ} {r : ℝ} (hX : hsSq X ≤ Fintype.card R * r ^ 2) :
    let η := condition j (projector u *ᵥ v) ψ
    let Q := removeOrbital (projector u) (projector u *ᵥ v)
    ‖pair η (slot i X η) - (mass η : ℂ) * (hs Q X / Fintype.card (Remaining j))‖ ^ 2 ≤
      (2 * r) ^ 2 * mass η * (missing (projector u) η / Fintype.card (Remaining j)) := by
  have h := (ha.conditioned j (projector u *ᵥ v)).compare_projection i X _
    (hu.removed_bound j v) (conditional_test_hsSq j i hX)
  rw [ha.remove_missing, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact h.trans_eq (by ring)

theorem OrthonormalList.condition_reference {u : R → ι → ℂ} (hu : OrthonormalList u)
    (j : R) (i : Remaining j) (v : ι → ℂ) (X : Matrix ι ι ℂ) :
    let ξ := condition j v (slater u)
    let Q := removeOrbital (projector u) (projector u *ᵥ v)
    pair ξ (slot i X ξ) = (mass ξ : ℂ) * (hs Q X / Fintype.card (Remaining j)) := by
  have hn : (0 : ℝ) < Fintype.card (Remaining j) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hX : hsSq X ≤ Fintype.card R * (Real.sqrt (hsSq X)) ^ 2 := by
    rw [Real.sq_sqrt (hsSq_nonneg X)]
    exact le_mul_of_one_le_left (hsSq_nonneg X) (by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩)
  have h := (slater_alternating u).condition_reference hu j i v hX
  dsimp only at h ⊢
  rw [hu.condition_slater, hu.conditional_missing_zero, zero_div, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_sq_le_sq (by simpa using h) le_rfl) (norm_nonneg _)))

end CoulombDynamics.Fermion
