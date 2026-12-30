module

public import CoulombDynamics.Fermion.Differentiation

/-!
# Growth of the depleted population

The derivative of the depleted fraction vanishes at the determinant. Its
subsequent size is controlled by the square root of the depleted fraction.
A maximum on the whole compact time interval avoids division at a zero.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open CoulombDynamics.Model (Parameters Record interactionPotential)

namespace CoulombDynamics.Fermion

theorem sqrt_growth {f d : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (d t) t)
    (h₀ : f 0 = 0) (hn : ∀ t, 0 ≤ f t) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ t, ‖d t‖ ≤ C * Real.sqrt (f t)) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (f t) ≤ C * t := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht)
    hc.continuousOn
  have hbound : ∀ y ∈ Ico 0 t, ‖d y‖ ≤ C * Real.sqrt (f x) :=
    fun y hy => (hd y).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hmax (Set.Ico_subset_Icc_self hy))) hC)
  have hg := norm_image_sub_le_of_norm_deriv_le_segment' (f := f)
    (fun y _ => (hf y).hasDerivWithinAt) hbound x hx
  rw [h₀, sub_zero, Real.norm_of_nonneg (hn x), sub_zero] at hg
  refine (Real.sqrt_le_sqrt (hmax (Set.right_mem_Icc.mpr ht))).trans ?_
  rcases (Real.sqrt_nonneg (f x)).eq_or_lt with h | h
  · exact h.ge.trans (mul_nonneg hC ht)
  apply le_of_mul_le_mul_left _ h
  rw [← sq, Real.sq_sqrt (hn x)]
  exact hg.trans ((mul_le_mul_of_nonneg_left hx.2
    (mul_nonneg hC (Real.sqrt_nonneg _))).trans_eq (by ring))

variable {n m g W C : ℕ} {p : Parameters} {u : Fin n → Record m g → ℂ}

/-- The determinant is an eigenvector of its number operator. -/
theorem number_slater (hu : OrthonormalList u) :
    liftOne (projector u) (slater u) = (n : ℂ) • slater u := by
  funext x
  simp [liftOne, hu.slot_projector_slater, Finset.sum_apply]

theorem initial_response_zero (hu : OrthonormalList u) (p : Parameters) (t : ℝ) :
    response p t (projector u) (slater u) (slater u) = 0 := by
  rw [response, number_slater hu, pair_smul_left, pair_smul_right, pair_mulVec_adj,
    (Model.interactionPotential_hermitian p t).eq]
  simp

def depleted (p : Parameters) (u : Fin n → Record m g → ℂ) (i : Fin n) (t : ℝ) : ℝ :=
  miss i (projector u) (evolving p (slater u) t)

theorem depleted_eq (p : Parameters) (hu : OrthonormalList u) (i : Fin n) (t : ℝ) :
    depleted p u i t =
      ((n : ℝ) - (pair (evolving p (slater u) t)
        (liftOne (projector u) (evolving p (slater u) t))).re) / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have h := hu.missing_of_alternating (evolving_alt p (slater_alternating u) t) i
  rw [missing, Fintype.card_fin, evolving_mass, mass_of_pair hu.slater_unit, mul_one] at h
  rw [h, mul_div_cancel_left₀ _ hn]
  rfl

theorem deriv_depleted (p : Parameters) (hu : OrthonormalList u) (i : Fin n) (t : ℝ) :
    HasDerivAt (depleted p u i)
      (-(response p t (projector u) (evolving p (slater u) t) (evolving p (slater u) t)).re / n) t := by
  rw [show depleted p u i = _ from funext (depleted_eq p hu i)]
  exact ((deriv_expected p (show (projector u).IsHermitian from projector_adj u)
    (slater u) t).const_sub (n : ℝ)).div_const _

theorem packet_projector_of_list (hu : OrthonormalList u) (hs : ∀ j, Narrow W (u j)) :
    PacketProjector n W (projector u) := ⟨n, le_rfl, u, hu, hs, rfl⟩

theorem depleted_growth (hp : p.Admissible n C) (hW : 0 < W)
    (hu : OrthonormalList u) (hs : ∀ j, Narrow W (u j)) (i : Fin n)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (depleted p u i t) ≤ responseScale p n C W / n * t := by
  refine sqrt_growth (deriv_depleted p hu i) ?_ (fun _ => mass_nonneg _)
    (div_nonneg (responseScale_nonneg _ _ _ _) (Nat.cast_nonneg _)) ?_ ht
  · simp [depleted, hu.miss_slater]
  intro s
  have h := (packet_projector_of_list hu hs).response_change hp hW s hu
    (evolving_alt p (slater_alternating u) s)
    ((evolving_mass p (slater u) s).trans (mass_of_pair hu.slater_unit)) i
  rw [initial_response_zero hu, sub_zero] at h
  rw [norm_div, norm_neg, Real.norm_natCast, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans h) (Nat.cast_nonneg _)

end CoulombDynamics.Fermion
