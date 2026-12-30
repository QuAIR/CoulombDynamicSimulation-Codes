module

public import CoulombDynamics.Fermion.Growth

/-!
# Quadratic remainder of the orbital response

The interaction-picture derivative at the initial determinant is integrated
without changing the actual many-body evolution. The error estimate incurs
only the depleted fraction, which was controlled independently of overlap
with that determinant.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open CoulombDynamics.Model (Parameters Record interaction)

namespace CoulombDynamics.Fermion

variable {n m g W C : ℕ} {p : Parameters} {u : Fin n → Record m g → ℂ} {X : OrbOp m g}

def orbitalMean (X : OrbOp m g) (ψ : State n m g) : ℝ := (pair ψ (liftOne X ψ)).re

def linearResponse (p : Parameters) (X : OrbOp m g) (ψ : State n m g) (h : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..h, (response p t X ψ ψ).re

theorem deriv_linearResponse (p : Parameters) (X : OrbOp m g) (ψ : State n m g) (h : ℝ) :
    HasDerivAt (linearResponse p X ψ) (response p h X ψ ψ).re h := by
  have hc : Continuous (fun t => (response p t X ψ ψ).re) :=
    Complex.continuous_re.comp (continuous_response p X ψ ψ)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

@[simp] theorem linearResponse_zero (p : Parameters) (X : OrbOp m g) (ψ : State n m g) :
    linearResponse p X ψ 0 = 0 := by simp [linearResponse]

/-- The remainder scale is quadratic in time and cubic in the particle number. -/
def quadraticError (p : Parameters) (n C W : ℕ) (h : ℝ) : ℝ :=
  responseScale p n C W * (responseScale p n C W / n * h) * h

theorem quadraticError_eq (p : Parameters) (C W : ℕ) (h : ℝ) (hn : 0 < n) :
    quadraticError p n C W h =
      (16 * (2 + (C : ℝ)) * 34) ^ 2 * n ^ 3 * h ^ 2 * (W / p.side) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hl := p.side_pos.ne'
  unfold quadraticError responseScale localScale
  field_simp

/-- Finite-packet instance of the quadratic response estimate. -/
theorem PacketProjector.quadratic_response (hX : PacketProjector n W X)
    (hp : p.Admissible n C) (hW : 0 < W) (hu : OrthonormalList u)
    (hs : ∀ j, Narrow W (u j)) (i : Fin n) {h : ℝ} (hh : 0 ≤ h) :
    |orbitalMean X (evolving p (slater u) h) - orbitalMean X (slater u) -
      linearResponse p X (slater u) h| ≤ quadraticError p n C W h := by
  let ψ := slater u
  let f := fun t => orbitalMean X (evolving p ψ t) - linearResponse p X ψ t
  let d := fun t => (response p t X (evolving p ψ t) (evolving p ψ t)).re -
      (response p t X ψ ψ).re
  have hf (t : ℝ) : HasDerivAt f (d t) t :=
    (deriv_expected p hX.hermitian ψ t).sub (deriv_linearResponse p X ψ t)
  have hc := responseScale_nonneg p n C W
  have hd : ∀ t ∈ Ico 0 h,
      ‖d t‖ ≤ responseScale p n C W * (responseScale p n C W / n * h) := by
    intro t ht
    unfold d
    rw [Real.norm_eq_abs, ← Complex.sub_re]
    have hψ := evolving_alt p (slater_alternating u) t
    have hm := (evolving_mass p ψ t).trans (mass_of_pair hu.slater_unit)
    exact (Complex.abs_re_le_norm _).trans ((hX.response_change hp hW t hu hψ hm i).trans
      (mul_le_mul_of_nonneg_left ((depleted_growth hp hW hu hs i ht.1).trans
        (mul_le_mul_of_nonneg_left ht.2.le (div_nonneg hc (Nat.cast_nonneg _)))) hc))
  have hr := norm_image_sub_le_of_norm_deriv_le_segment' (f := f)
    (fun t _ => (hf t).hasDerivWithinAt) hd h (right_mem_Icc.mpr hh)
  simpa only [f, ψ, evolving_zero, linearResponse_zero, sub_zero, Real.norm_eq_abs,
    quadraticError, sub_right_comm] using hr

theorem Alternating.liftOne_alt {ψ : State n m g} (ha : Alternating ψ) (X : OrbOp m g) :
    Alternating (liftOne X ψ) := by
  intro i j hij x
  have he : (fun z => ψ (z ∘ Equiv.swap i j)) = -ψ := funext (ha i j hij)
  simp only [liftOne, Finset.sum_apply, slot_relabel, he, slot_neg, Pi.neg_apply,
    Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Fintype.sum_equiv (Equiv.swap i j) _ _ fun _ => rfl)

theorem PacketProjector.mixed_change (hX : PacketProjector n W X)
    (hp : p.Admissible n C) (hW : 0 < W) {ψ φ : State n m g} (ha : Alternating ψ)
    (hb : Alternating φ) {h : ℝ} (hh : 0 ≤ h) :
    ‖pair (evolving p ψ h) (liftOne X (evolving p φ h)) - pair ψ (liftOne X φ)‖ ≤
      responseScale p n C W * Real.sqrt (mass ψ) * Real.sqrt (mass φ) * h := by
  have hd (t : ℝ) :
      ‖response p t X (evolving p ψ t) (evolving p φ t)‖ ≤
        responseScale p n C W * Real.sqrt (mass ψ) * Real.sqrt (mass φ) := by
    simpa only [evolving_mass] using
      hX.response_bound hp hW t (evolving_alt p ha t) (evolving_alt p hb t)
  simpa only [evolving_zero, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t => pair (evolving p ψ t) (liftOne X (evolving p φ t)))
      (f' := fun t => response p t X (evolving p ψ t) (evolving p φ t))
      (a := 0) (b := h) (fun t _ => (deriv_mixed p hX.hermitian ψ φ t).hasDerivWithinAt)
      (fun t _ => hd t) h (right_mem_Icc.mpr hh)

def observableChange (p : Parameters) (X : OrbOp m g) (ψ : State n m g) (h : ℝ) :=
  (interaction p h)ᴴ *ᵥ liftOne X (evolving p ψ h) - liftOne X ψ

/-- Operator change on every normalized alternating state. -/
theorem PacketProjector.observable_change (hX : PacketProjector n W X)
    (hp : p.Admissible n C) (hW : 0 < W) {ψ : State n m g} (ha : Alternating ψ)
    (hψ : mass ψ = 1) {h : ℝ} (hh : 0 ≤ h) :
    ampNorm (observableChange p X ψ h) ≤ responseScale p n C W * h := by
  let v := observableChange p X ψ h
  have hv : Alternating v :=
    (Model.pullback_alternating .interaction p h
      ((evolving_alt p ha h).liftOne_alt X)).sub (ha.liftOne_alt X)
  have hb := hX.mixed_change hp hW hv ha hh
  have he : pair (evolving p v h) (liftOne X (evolving p ψ h)) - pair v (liftOne X ψ) =
      pair v v := by
    change pair (interaction p h *ᵥ v) _ - _ = pair v
      ((interaction p h)ᴴ *ᵥ liftOne X (evolving p ψ h) - liftOne X ψ)
    rw [pair_sub_right, pair_mulVec_adj (interaction p h)ᴴ, conjTranspose_conjTranspose]
  rw [he, hψ, Real.sqrt_one, mul_one, pair_real v, Complex.norm_real,
    Real.norm_of_nonneg (pair_self_nonneg v)] at hb
  change mass v ≤ _ at hb
  rw [← ampNorm_sq, Real.sqrt_sq (ampNorm_nonneg _)] at hb
  rcases (ampNorm_nonneg v).eq_or_lt with hz | hz
  · exact hz.ge.trans (mul_nonneg (responseScale_nonneg _ _ _ _) hh)
  apply le_of_mul_le_mul_left _ hz
  rw [← sq]
  exact hb.trans_eq (by ring)

end CoulombDynamics.Fermion
