module

public import CoulombDynamics.Fermion.FrameTest

/-!
# Two-record response controlled by depletion

Finite-frame version of the two-record response lemma. Both estimates use
the same Hilbert–Schmidt scale and refer to the original state, before
conditioning. No assumption about a lower bound on branch masses is used.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace CoulombDynamics.Fermion

variable {ι R κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] [Fintype κ]
variable {Y : κ → ι → ℂ} {X : κ → Matrix ι ι ℂ} {r : ℝ}

theorem IsFrame.probability_error (hY : IsFrame Y) (j : R) (i : Remaining j)
    {u : R → ι → ℂ} (hu : OrthonormalList u)
    {ψ : (R → ι) → ℂ} (ha : Alternating ψ) (hψ : mass ψ = 1)
    (hr : 0 ≤ r) (hX : ∀ k, hsSq (X k) ≤ Fintype.card R * r ^ 2) :
    ‖referenceMean j u Y X ψ - branches j i Y X (slater u) (slater u)‖ ≤
      Real.sqrt 2 * r * miss j (projector u) ψ := by
  let p := fun k => mass (condition j (projector u *ᵥ Y k) ψ)
  let q := fun k => mass (condition j (Y k) (slater u))
  have hsum : ∑ k, (q k - p k) = miss j (projector u) ψ := by
    unfold p q
    rw [Finset.sum_sub_distrib, hY.mass_sum, hY.projected_mass, hu.slot_projector_mass,
      hu.miss_eq, hψ, mass_of_pair hu.slater_unit]
  rw [referenceMean, branches, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hle : p k ≤ q k := ha.projected_mass_le hu hψ j (Y k)
  have he := hu.condition_reference j i (Y k) (X k)
  dsimp only at he
  rw [he, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, mul_comm]
  exact mul_le_mul_of_nonneg_right (conditional_reference_bound j i
    (hu.removed_bound j (Y k)) hr (hX k)) (sub_nonneg.mpr hle)

theorem IsFrame.two_record_norm (hY : IsFrame Y) {i j : R} (hij : i ≠ j)
    {ψ : (R → ι) → ℂ} (ha : Alternating ψ) (hψ : mass ψ = 1)
    (hr : 0 ≤ r) (hX : ∀ k, hsSq (X k) ≤ Fintype.card R * r ^ 2) :
    ‖pair ψ (frameTest i j Y X ψ)‖ ≤ Real.sqrt 2 * r := by
  let i' : Remaining j := ⟨i, hij⟩
  have h := hY.branch_norm j i' (fun k => ha.conditioned j (Y k))
    (fun k => ha.conditioned j (Y k)) hr hX
  rw [← pair_frameTest, hψ, Real.sqrt_one, mul_one, mul_one] at h
  exact h

/-- The two estimates in the finite-frame form of the conditional response lemma. -/
theorem IsFrame.two_record (hY : IsFrame Y) {i j : R} (hij : i ≠ j)
    {u : R → ι → ℂ} (hu : OrthonormalList u)
    {ψ : (R → ι) → ℂ} (ha : Alternating ψ) (hψ : mass ψ = 1)
    (hr : 0 ≤ r) (hX : ∀ k, hsSq (X k) ≤ Fintype.card R * r ^ 2) :
    ‖pair ψ (frameTest i j Y X ψ)‖ ≤ Real.sqrt 2 * r ∧
    ‖pair ψ (frameTest i j Y X ψ) - pair (slater u) (frameTest i j Y X (slater u))‖ ≤
      8 * r * Real.sqrt (miss j (projector u) ψ) := by
  refine ⟨hY.two_record_norm hij ha hψ hr hX, ?_⟩
  let i' : Remaining j := ⟨i, hij⟩
  let η := slot j (projector u) ψ
  rw [pair_frameTest j i', pair_frameTest j i']
  refine (norm_sub_le_norm_sub_add_norm_sub _ (branches j i' Y X η η) _).trans ?_
  refine (add_le_add (hY.projection_error j i' hu ha hψ hr hX)
    (norm_sub_le_norm_sub_add_norm_sub _ (referenceMean j u Y X ψ) _)).trans ?_
  refine (add_le_add le_rfl (add_le_add (hY.conditional_error j i' hu ha hψ hr hX)
    (hY.probability_error j i' hu ha hψ hr hX))).trans ?_
  let d := miss j (projector u) ψ
  have hd : 0 ≤ d := mass_nonneg _
  have hd' : d ≤ 1 := (hu.miss_le j ψ).trans_eq hψ
  have he : d ≤ Real.sqrt d := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hd, sq]
    exact mul_le_of_le_one_left hd hd'
  have ha₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ Real.sqrt 2 * r by positivity)
  have ha₂ : Real.sqrt 2 ≤ 2 := by
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  have ha₃ := mul_le_mul_of_nonneg_right ha₂ (show 0 ≤ r * Real.sqrt d by positivity)
  unfold d at *
  linarith

end CoulombDynamics.Fermion
