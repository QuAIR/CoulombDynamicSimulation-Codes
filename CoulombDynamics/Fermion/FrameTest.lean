module

public import CoulombDynamics.Fermion.ConditionalDensity

/-!
# Finite-frame two-record test

We separate the cost of projecting the measured orbital from the cost of
comparing conditional densities. Norm estimates are made before summation,
so the test matrices need not be Hermitian or independent of the outcome.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace CoulombDynamics.Fermion

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [Fintype R] [DecidableEq R]

/-- Conditional expression for one matrix element of the two-record test. -/
def branches (j : R) (i : Remaining j) (Y : κ → ι → ℂ) (X : κ → Matrix ι ι ℂ)
    (ψ φ : (R → ι) → ℂ) : ℂ :=
  ∑ k, pair (condition j (Y k) ψ) (slot i (X k) (condition j (Y k) φ))

/-- Two-label observable expressed as a finite sum of product operators. -/
def frameTest (i j : R) (Y : κ → ι → ℂ) (X : κ → Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) :=
  ∑ k, slot i (X k) (slot j (outer (Y k) (Y k)) ψ)

theorem pair_frameTest (j : R) (i : Remaining j) (Y : κ → ι → ℂ) (X : κ → Matrix ι ι ℂ)
    (ψ φ : (R → ι) → ℂ) :
    pair ψ (frameTest i.val j Y X φ) = branches j i Y X ψ φ := by
  simp only [frameTest, pair_sum_right, branches, ← condition_slot_ne, pair_condition,
    slot_comm i.property]

omit [Fintype R] in
theorem condition_sub_state (j : R) (v : ι → ℂ) (ψ φ : (R → ι) → ℂ) :
    condition j v (ψ - φ) = condition j v ψ - condition j v φ := by
  ext
  simp [condition, mul_sub, Finset.sum_sub_distrib]

theorem branches_sub_left (j : R) (i : Remaining j) (Y : κ → ι → ℂ) (X : κ → Matrix ι ι ℂ)
    (ψ φ η : (R → ι) → ℂ) :
    branches j i Y X (ψ - φ) η = branches j i Y X ψ η - branches j i Y X φ η := by
  simp only [branches, condition_sub_state, pair_sub_left, Finset.sum_sub_distrib]

theorem branches_sub_right (j : R) (i : Remaining j) (Y : κ → ι → ℂ) (X : κ → Matrix ι ι ℂ)
    (ψ φ η : (R → ι) → ℂ) :
    branches j i Y X ψ (φ - η) = branches j i Y X ψ φ - branches j i Y X ψ η := by
  simp only [branches, condition_sub_state, slot_sub, pair_sub_right, Finset.sum_sub_distrib]

omit [Fintype ι] [Fintype R] in
theorem Alternating.sub {ψ φ : (R → ι) → ℂ} (h : Alternating ψ) (h' : Alternating φ) :
    Alternating (ψ - φ) := by
  intro i j hij x
  simp only [Pi.sub_apply, h i j hij, h' i j hij, neg_sub_neg, neg_sub]

theorem Alternating.condition_projector {ψ : (R → ι) → ℂ} (h : Alternating ψ)
    (j : R) (v : ι → ℂ) (u : R → ι → ℂ) :
    Alternating (condition j v (slot j (projector u) ψ)) := by
  rw [condition_slot, projector_adj]
  exact h.conditioned _ _

theorem Alternating.condition_remainder {ψ : (R → ι) → ℂ} (h : Alternating ψ)
    (j : R) (v : ι → ℂ) (u : R → ι → ℂ) :
    Alternating (condition j v (ψ - slot j (projector u) ψ)) := by
  rw [condition_sub_state]
  exact (h.conditioned _ _).sub (h.condition_projector _ _ _)

variable [DecidableEq ι] {Y : κ → ι → ℂ} {X : κ → Matrix ι ι ℂ} {r : ℝ}

theorem IsFrame.branch_norm (hY : IsFrame Y) (j : R) (i : Remaining j)
    {ψ φ : (R → ι) → ℂ} (ha : ∀ k, Alternating (condition j (Y k) ψ))
    (hb : ∀ k, Alternating (condition j (Y k) φ)) (hr : 0 ≤ r)
    (hX : ∀ k, hsSq (X k) ≤ Fintype.card R * r ^ 2) :
    ‖branches j i Y X ψ φ‖ ≤ Real.sqrt 2 * r * Real.sqrt (mass ψ) * Real.sqrt (mass φ) := by
  rw [branches, ← hY.mass_sum j ψ, ← hY.mass_sum j φ]
  exact sum_branch_norm _ _ _ (fun _ => mass_nonneg _) (fun _ => mass_nonneg _)
    (by positivity) fun k => (ha k).transition_bound (hb k) i _ (conditional_test_hsSq j i (hX k))

theorem IsFrame.projection_error (hY : IsFrame Y) (j : R) (i : Remaining j)
    {u : R → ι → ℂ} (hu : OrthonormalList u)
    {ψ : (R → ι) → ℂ} (ha : Alternating ψ) (hψ : mass ψ = 1)
    (hr : 0 ≤ r) (hX : ∀ k, hsSq (X k) ≤ Fintype.card R * r ^ 2) :
    let η := slot j (projector u) ψ
    ‖branches j i Y X ψ ψ - branches j i Y X η η‖ ≤
      2 * Real.sqrt 2 * r * Real.sqrt (miss j (projector u) ψ) := by
  let η := slot j (projector u) ψ
  have h₁ := hY.branch_norm j i (fun k => ha.condition_remainder j (Y k) u)
    (fun k => ha.conditioned j (Y k)) hr hX
  have h₂ := hY.branch_norm j i (fun k => ha.condition_projector j (Y k) u)
    (fun k => ha.condition_remainder j (Y k) u) hr hX
  rw [branches_sub_left, hψ, Real.sqrt_one, mul_one] at h₁
  rw [branches_sub_right] at h₂
  have hm : Real.sqrt (mass η) ≤ 1 := by
    exact (Real.sqrt_le_sqrt ((hu.slot_mass_le j ψ).trans_eq hψ)).trans_eq Real.sqrt_one
  refine (norm_sub_le_norm_sub_add_norm_sub _ (branches j i Y X η ψ) _).trans ?_
  refine (add_le_add h₁ h₂).trans ?_
  unfold miss
  have hh := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ Real.sqrt 2 * r * Real.sqrt (mass (ψ - η)) by positivity)
  unfold η at *
  linarith

/-- Average of a test on the conditional reference subspaces. -/
def referenceMean (j : R) (u : R → ι → ℂ) (Y : κ → ι → ℂ)
    (X : κ → Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) : ℂ :=
  ∑ k, (mass (condition j (projector u *ᵥ Y k) ψ) : ℂ) *
    (hs (removeOrbital (projector u) (projector u *ᵥ Y k)) (X k) / Fintype.card (Remaining j))

theorem IsFrame.conditional_error (hY : IsFrame Y) (j : R) (i : Remaining j)
    {u : R → ι → ℂ} (hu : OrthonormalList u)
    {ψ : (R → ι) → ℂ} (ha : Alternating ψ) (hψ : mass ψ = 1)
    (hr : 0 ≤ r) (hX : ∀ k, hsSq (X k) ≤ Fintype.card R * r ^ 2) :
    let η := slot j (projector u) ψ
    ‖branches j i Y X η η - referenceMean j u Y X ψ‖ ≤
      2 * r * Real.sqrt (miss j (projector u) ψ) := by
  let f := fun k => condition j (projector u *ᵥ Y k) ψ
  have hn : (0 : ℝ) < Fintype.card (Remaining j) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have ha' : (∑ k, mass (f k)) ≤ 1 := by
    rw [show (∑ k, mass (f k)) = _ from hY.projected_mass j u ψ]
    exact (hu.slot_mass_le j ψ).trans_eq hψ
  have hb' : (∑ k, missing (projector u) (f k) / Fintype.card (Remaining j)) ≤
      miss j (projector u) ψ := by
    rw [← Finset.sum_div, div_le_iff₀ hn, mul_comm]
    exact hY.projected_missing hu j ha
  dsimp only
  simp only [branches, condition_slot, projector_adj, referenceMean, ← Finset.sum_sub_distrib]
  refine (sum_branch_norm _ (fun k => mass (f k))
    (fun k => missing (projector u) (f k) / Fintype.card (Remaining j))
    (fun _ => mass_nonneg _) (fun _ => div_nonneg (missing_nonneg hu _) hn.le)
    (show 0 ≤ 2 * r by positivity) (fun k => ha.condition_reference hu j i _ (hX k))).trans ?_
  apply mul_le_mul _ (Real.sqrt_le_sqrt hb') (Real.sqrt_nonneg _) (by positivity)
  exact mul_le_of_le_one_right (by positivity) ((Real.sqrt_le_sqrt ha').trans_eq Real.sqrt_one)

end CoulombDynamics.Fermion
