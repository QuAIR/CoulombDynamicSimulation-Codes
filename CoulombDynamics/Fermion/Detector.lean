module

public import CoulombDynamics.Fermion.Companion

/-!
# Comparison with the response of the detector

The convergence bounds for the two quadrature projections are applied
separately before taking their difference. Both projections use the same
initial determinant and the same full many-electron evolution.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open CoulombDynamics.Model (Parameters Record interaction)

namespace CoulombDynamics.Fermion

variable {n m g k W C : ℕ} {p : Parameters}

theorem liftOne_sub (X Y : OrbOp m g) (ψ : State n m g) :
    liftOne (X - Y) ψ = liftOne X ψ - liftOne Y ψ := by
  funext
  simp [liftOne, slot, Finset.sum_apply, sub_mul, Finset.sum_sub_distrib]

theorem orbitalMean_sub (X Y : OrbOp m g) (ψ : State n m g) :
    orbitalMean (X - Y) ψ = orbitalMean X ψ - orbitalMean Y ψ := by
  rw [orbitalMean, liftOne_sub, pair_sub_right, Complex.sub_re]
  rfl

theorem response_sub (p : Parameters) (t : ℝ) (X Y : OrbOp m g) (ψ φ : State n m g) :
    response p t (X - Y) ψ φ = response p t X ψ φ - response p t Y ψ φ := by
  simp only [response, liftOne_sub, pair_sub_right, pair_sub_left]
  ring

theorem linearResponse_sub (p : Parameters) (X Y : OrbOp m g) (ψ : State n m g) (h : ℝ) :
    linearResponse p (X - Y) ψ h = linearResponse p X ψ h - linearResponse p Y ψ h := by
  simp only [linearResponse, response_sub, Complex.sub_re]
  exact intervalIntegral.integral_sub
    ((Complex.continuous_re.comp (continuous_response p X ψ ψ)).intervalIntegrable _ _)
    ((Complex.continuous_re.comp (continuous_response p Y ψ ψ)).intervalIntegrable _ _)

theorem observableChange_sub (p : Parameters) (X Y : OrbOp m g) (ψ : State n m g) (h : ℝ) :
    observableChange p (X - Y) ψ h =
      observableChange p X ψ h - observableChange p Y ψ h := by
  simp only [observableChange, liftOne_sub, Matrix.mulVec_sub]
  abel

namespace Companions

variable (D : Companions n m g k)

/-- Each active pair fits on at most two packet cubes. -/
def Fits (W : ℕ) : Prop :=
  (∀ i, Narrow W (D.occ i)) ∧ ∀ i z, Narrow W (D.mix z i)

include D in
theorem fits_index : k ≤ n := by
  simpa using Fintype.card_le_of_injective D.index D.index.injective

theorem minus_projector (hd : D.Fits W) : PacketProjector n W (projector (D.mix (-Complex.I))) :=
  ⟨k, D.fits_index, _, D.mix_minus, fun i => hd.2 i _, rfl⟩

theorem plus_projector (hd : D.Fits W) : PacketProjector n W (projector (D.mix Complex.I)) :=
  ⟨k, D.fits_index, _, D.mix_plus, fun i => hd.2 i _, rfl⟩

theorem detector_change (hd : D.Fits W) (hp : p.Admissible n C) (hW : 0 < W)
    {ψ : State n m g} (ha : Alternating ψ) (hψ : mass ψ = 1) {h : ℝ} (hh : 0 ≤ h) :
    ampNorm (observableChange p D.observable ψ h) ≤ 2 * responseScale p n C W * h := by
  rw [observable, observableChange_sub]
  have h₁ := (D.minus_projector hd).observable_change hp hW ha hψ hh
  have h₂ := (D.plus_projector hd).observable_change hp hW ha hψ hh
  unfold ampNorm at *
  rw [WithLp.toLp_sub]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem detector_mean (hd : D.Fits W) (hp : p.Admissible n C) (hW : 0 < W)
    (i : Fin n) {h : ℝ} (hh : 0 ≤ h) :
    linearResponse p D.observable (slater D.occ) h - 2 * quadraticError p n C W h ≤
      orbitalMean D.observable (evolving p (slater D.occ) h) := by
  have h₁ := (D.minus_projector hd).quadratic_response hp hW D.normalized hd.1 i hh
  have h₂ := (D.plus_projector hd).quadratic_response hp hW D.normalized hd.1 i hh
  have h₀ : orbitalMean D.observable (slater D.occ) = 0 := by
    rw [orbitalMean, D.mean_zero, Complex.zero_re]
  rw [observable, orbitalMean_sub] at h₀
  rw [observable, orbitalMean_sub, linearResponse_sub]
  linarith [le_of_abs_le h₂, neg_le_of_abs_le h₁]

theorem detector_variance : mass (liftOne D.observable (slater D.occ)) ≤ n := by
  rw [← ampNorm_sq]
  simpa only [Fintype.card_fin] using! D.normalized.slater_second_moment D.observable D.observable_norm D.mean_zero

theorem detector_second (hd : D.Fits W) (hp : p.Admissible n C) (hW : 0 < W)
    {h : ℝ} (hh : 0 ≤ h) :
    mass (liftOne D.observable (evolving p (slater D.occ) h)) ≤
      (Real.sqrt n + 2 * responseScale p n C W * h) ^ 2 := by
  let Φ := slater D.occ
  let f := liftOne D.observable (evolving p Φ h)
  have hu : (interaction p h : Model.Op n m g)ᴴ ∈ unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (interaction p h : Model.Op n m g)ᴴ * ((interaction p h)ᴴ)ᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact (Model.interaction_unitary p h).1
  have h₁ : ampNorm (liftOne D.observable Φ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le ((ampNorm_sq _).le.trans D.detector_variance)
  have h₂ := D.detector_change hd hp hW (slater_alternating D.occ)
    (mass_of_pair D.normalized.slater_unit) hh
  have he : liftOne D.observable Φ + observableChange p D.observable Φ h =
      (interaction p h)ᴴ *ᵥ f := by
    rw [observableChange, add_sub_cancel]
  change mass f ≤ _
  rw [← mass_unitary hu, ← he, ← ampNorm_sq]
  exact pow_le_pow_left₀ (ampNorm_nonneg _)
    ((ampNorm_add_le _ _).trans (add_le_add h₁ h₂)) 2

end Companions

end CoulombDynamics.Fermion
