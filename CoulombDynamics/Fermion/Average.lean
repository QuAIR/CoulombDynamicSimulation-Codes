module

public import CoulombDynamics.Fermion.Translated

/-!
# One center for the whole interval

Averaging removes the nuclear contribution at every time. We integrate
the sum before picking the center so the initial state and the observable
are fixed throughout the experiment.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open CoulombDynamics.Model (Parameters)

namespace CoulombDynamics.Fermion

variable {m n g k M W d r : ℕ} {p : Parameters} {h t : ℝ}

theorem interval_average (hd : 0 < d) (hh : 0 ≤ h)
    (f : Fin d → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) {c : ℝ}
    (hs : ∀ t ∈ Set.Icc 0 h, (d : ℝ) * c ≤ ∑ i, f i t) :
    ∃ i, h * c ≤ ∫ t in (0 : ℝ)..h, f i t := by
  have hi (i : Fin d) (_ : i ∈ univ) : IntervalIntegrable (f i) volume 0 h :=
    (hf i).intervalIntegrable _ _
  have ht : Continuous (fun t => ∑ i, f i t) := continuous_finsetSum _ (fun i _ => hf i)
  have hl : ∑ _ : Fin d, h * c ≤ ∑ i, ∫ t in (0 : ℝ)..h, f i t := by
    rw [← intervalIntegral.integral_finsetSum hi]
    refine le_trans ?_ (intervalIntegral.integral_mono_on hh intervalIntegrable_const
      (ht.intervalIntegrable _ _) hs)
    rw [intervalIntegral.integral_const, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring_nf
    exact le_rfl
  obtain ⟨i,_,he⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty_iff.mpr ⟨⟨0,hd⟩⟩) hl
  exact ⟨i,he⟩

theorem ordered_pairs_le (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (f : Fin k → Fin k → ℝ) (hdiag : ∀ i, f i i = 0)
    (hoff : ∀ i j, i ≠ j → c ≤ f i j) : (k : ℝ)^2 * c ≤ 2 * ∑ i, ∑ j, f i j := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsum (i : Fin k) : (k : ℝ) * c - c ≤ ∑ j, f i j := by
    calc
      _ = ∑ j, (c - if i = j then c else 0) := by
        rw [Finset.sum_sub_distrib]
        simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => ?_
        split
        · subst j
          rw [sub_self, hdiag]
        rename_i hne
        rw [sub_zero]
        exact hoff i j hne
  have h := Finset.sum_le_sum (s := univ) (fun i _ => hsum i)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h
  have hb : (k : ℝ) ^ 2 ≤ 2 * k * (k - 1 : ℝ) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hb hc]

namespace Packing

variable (P : Packing n m g k M (4*r))

theorem pair_effect_lower (hk : 2 ≤ k) (ht : 0 ≤ t) (hth : t ≤ h)
    (hsmall : 384 * M * ((4*r : ℕ) : ℝ) * h / p.side ^ 2 ≤ 1) :
    (k : ℝ)^2 * (((4*r : ℕ) : ℝ) / p.side / 4194304) ≤ 2 * P.detector.pairEffect p t := by
  have := p.side_pos
  have hr : 0 < r := by have := P.width_pos; omega
  unfold Companions.pairEffect
  refine ordered_pairs_le hk (by positivity) _ (fun i => by simp) ?_
  intro i j hij
  rw [P.active, P.active]
  exact collision_lower (P.inside i) (P.neighbor i) (P.inside j) P.cutoff hr ht hth
    hsmall P.spin (P.apart i j hij)

theorem sum_readout (p : Parameters) (t : ℝ) :
    ∑ j : Fin (2 * (4*r)), (P.detector.translated (center j)).readout p t =
      ((2 * (4*r) : ℕ) : ℝ) * (2 * P.detector.pairEffect p t) := by
  refine P.detector.translated_sum p t _ (fun i h => ⟨_, P.idle h⟩) ?_
  intro a
  rw [P.active]
  exact longitudinal_cancellation _ _ _ _ _ (fun v e => adjacent_nonzero e)

include P in
theorem favorable_center (hk : 2 ≤ k) (hh : 0 ≤ h)
    (hsmall : 384 * M * ((4*r : ℕ) : ℝ) * h / p.side ^ 2 ≤ 1) :
    ∃ D : Companions n m g k, D.Fits (4*r) ∧
      h * ((k : ℝ)^2 * (((4*r : ℕ) : ℝ) / p.side / 4194304)) ≤
        linearResponse p D.observable (slater D.occ) h := by
  have hd : 0 < 2 * (4*r) := Nat.mul_pos (by decide) P.width_pos
  let c := (k : ℝ)^2 * (((4*r : ℕ) : ℝ) / p.side / 4194304)
  obtain ⟨j,hj⟩ := interval_average hd hh
    (fun j => (P.detector.translated (center j)).readout p)
    (fun _ => Companions.readout_continuous _ _) (c := c) (by
      intro t ht
      rw [P.sum_readout]
      exact mul_le_mul_of_nonneg_left (P.pair_effect_lower hk ht.1 ht.2 hsmall)
        (Nat.cast_nonneg _))
  exact ⟨_, P.detector.translated_fits P.fits (center j), hj⟩

end Packing

end CoulombDynamics.Fermion
