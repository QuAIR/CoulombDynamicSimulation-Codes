module

public import CoulombDynamics.Fermion.Depletion
public import Mathlib.Tactic.Positivity

/-!
# Bounds for one-record response and conditional comparisons

For a nonzero branch the reference projection is obtained by removing the
measured orbital. For a zero branch both sides vanish, so our estimate has no
inverse branch probability. All sums are finite.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate

namespace CoulombDynamics.Fermion

variable {ι κ R : Type*}

theorem sum_branch_norm [Fintype κ] (z : κ → ℂ) (a b : κ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, ‖z k‖ ^ 2 ≤ c ^ 2 * a k * b k) :
    ‖∑ k, z k‖ ≤ c * Real.sqrt (∑ k, a k) * Real.sqrt (∑ k, b k) := by
  calc
    _ ≤ ∑ k, ‖z k‖ := norm_sum_le _ _
    _ ≤ ∑ k, c * (Real.sqrt (a k) * Real.sqrt (b k)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (ha k), Real.sq_sqrt (hb k), ← mul_assoc]
      exact h k
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _ ha hb) hc

variable [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

omit [DecidableEq ι] in
theorem missing_nonneg {S : Type*} [Fintype S] [DecidableEq S] {u : S → ι → ℂ}
    (hu : OrthonormalList u) (ψ : (R → ι) → ℂ) : 0 ≤ missing (projector u) ψ := by
  rw [hu.missing_eq]
  exact Finset.sum_nonneg fun _ _ => mass_nonneg _

theorem Alternating.transition_bound {ψ φ : (R → ι) → ℂ} (ha : Alternating ψ)
    (hb : Alternating φ) (i : R) (X : Matrix ι ι ℂ)
    {c : ℝ} (hX : hsSq X ≤ Fintype.card R * c ^ 2) :
    ‖pair ψ (slot i X φ)‖ ^ 2 ≤ c ^ 2 * mass ψ * mass φ := by
  have hn : (0 : ℝ) < Fintype.card R := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have h := (hs_cauchy (transition ψ φ) X).trans
    (mul_le_mul (ha.transition_hsSq φ) hX (hsSq_nonneg X)
      ((hsSq_nonneg _).trans (ha.transition_hsSq φ)))
  rw [hs_transition, ha.pair_liftOne_eq hb X i, norm_mul, Complex.norm_natCast, mul_pow] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  exact h.trans_eq (by unfold mass; ring)

theorem Alternating.density_estimate {ψ : (R → ι) → ℂ} (ha : Alternating ψ)
    (P : Matrix ι ι ℂ) (hP : hsSq P ≤ Fintype.card R) :
    hsSq (density ψ - (mass ψ : ℂ) • P) ≤ 2 * mass ψ * missing P ψ := by
  rw [hsSq_sub_smul, hs_density, missing]
  have h := mul_le_mul_of_nonneg_left hP (sq_nonneg (mass ψ))
  unfold mass at *
  linarith [ha.density_hsSq]

theorem Alternating.compare_projection {ψ : (R → ι) → ℂ} (ha : Alternating ψ) (i : R)
    (X P : Matrix ι ι ℂ) (hP : hsSq P ≤ Fintype.card R)
    {c : ℝ} (hX : hsSq X ≤ Fintype.card R * c ^ 2) :
    ‖pair ψ (slot i X ψ) - (mass ψ : ℂ) * (hs P X / Fintype.card R)‖ ^ 2 ≤
      2 * c ^ 2 * mass ψ * (missing P ψ / Fintype.card R) := by
  have hn : (0 : ℝ) < Fintype.card R := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hn' : (Fintype.card R : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := (hs_cauchy (density ψ - (mass ψ : ℂ) • P) X).trans
    (mul_le_mul (ha.density_estimate P hP) hX (hsSq_nonneg X)
      ((hsSq_nonneg _).trans (ha.density_estimate P hP)))
  rw [hs_sub_left, hs_density, ha.pair_liftOne_eq ha X i, hs_smul_left, Complex.conj_ofReal] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  rw [← Complex.norm_natCast (Fintype.card R), ← mul_pow, ← norm_mul, mul_sub,
    mul_left_comm (Fintype.card R : ℂ) (mass ψ : ℂ), mul_div_cancel₀ _ hn', Complex.norm_natCast]
  exact h.trans_eq (by field_simp)

theorem Alternating.one_record {ψ : (R → ι) → ℂ} (ha : Alternating ψ)
    (hψ : mass ψ = 1) {u : R → ι → ℂ} (hu : OrthonormalList u)
    (i : R) (X : Matrix ι ι ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hX : hsSq X ≤ Fintype.card R * r ^ 2) :
    ‖pair ψ (slot i X ψ)‖ ≤ r ∧
    ‖pair ψ (slot i X ψ) - pair (slater u) (slot i X (slater u))‖ ≤
      Real.sqrt 2 * r * Real.sqrt (miss i (projector u) ψ) := by
  constructor
  · apply le_of_sq_le_sq _ hr
    simpa [hψ] using ha.transition_bound ha i X hX
  have hn : (0 : ℝ) < Fintype.card R := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hn' : (Fintype.card R : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := ha.compare_projection i X (projector u) hu.projector_hsSq.le hX
  rw [hψ, Complex.ofReal_one, one_mul, hu.missing_of_alternating ha,
    mul_div_cancel_left₀ _ hn.ne', ← hu.density_slater, hs_density,
    (slater_alternating u).pair_liftOne_eq (slater_alternating u) X i,
    mul_div_cancel_left₀ _ hn'] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (show 0 ≤ miss i (projector u) ψ from mass_nonneg _)]
  simpa only [mul_one, hu.density_slater] using h

end CoulombDynamics.Fermion
