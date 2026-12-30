module

public import CoulombDynamics.Fermion.GlobalEstimate

/-!
# Differentiation in the interaction picture

We differentiate mixed matrix elements, allowing different bra and ket
states. This gives both the orbital response and a bound for changes of
the observable in norm on the alternating sector.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator
open CoulombDynamics.Model (Parameters interaction interactionPotential)

namespace CoulombDynamics.Fermion

variable {ι : Type*} [Fintype ι]

theorem deriv_pair {f g : ℝ → ι → ℂ} {f' g' : ι → ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => pair (f t) (g t))
      (pair f' (g x) + pair (f x) g') x := by
  simp only [pair, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact ((hasDerivAt_pi.mp hf i).star).mul (hasDerivAt_pi.mp hg i)

theorem deriv_liftOne {R : Type*} [Fintype R] [DecidableEq R] {f : ℝ → (R → ι) → ℂ}
    {f' : (R → ι) → ℂ} {x : ℝ} (hf : HasDerivAt f f' x) (X : Matrix ι ι ℂ) :
    HasDerivAt (fun t => liftOne X (f t)) (liftOne X f') x := by
  apply HasDerivAt.fun_sum
  intro i _
  apply hasDerivAt_pi.mpr
  intro a
  unfold slot
  apply HasDerivAt.fun_sum
  intro y _
  exact (hasDerivAt_pi.mp hf _).const_mul _

variable [DecidableEq ι]

/-- Evaluation on a fixed vector, viewed as an operation on matrix-valued functions. -/
def applyTo (v : ι → ℂ) : Matrix ι ι ℂ →L[ℝ] (ι → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A *ᵥ v
      map_add' := fun A B => Matrix.add_mulVec A B v
      map_smul' := fun a A => Matrix.smul_mulVec a A v }

theorem deriv_mulVec {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (v : ι → ℂ) :
    HasDerivAt (fun t => f t *ᵥ v) (f' *ᵥ v) x :=
  (applyTo v).hasFDerivAt.comp_hasDerivAt x hf

variable {n m g : ℕ}

def evolving (p : Parameters) (ψ : State n m g) (t : ℝ) := interaction p t *ᵥ ψ

@[simp] theorem evolving_zero (p : Parameters) (ψ : State n m g) : evolving p ψ 0 = ψ := by
  simp [evolving]

theorem evolving_mass (p : Parameters) (ψ : State n m g) (t : ℝ) :
    mass (evolving p ψ t) = mass ψ := mass_unitary (Model.interaction_unitary p t) ψ

theorem evolving_alt (p : Parameters) {ψ : State n m g} (ha : Alternating ψ) (t : ℝ) :
    Alternating (evolving p ψ t) :=
  Model.preserves_fermions (fun σ => Model.permOp_interaction p σ t) ha

theorem deriv_evolving (p : Parameters) (ψ : State n m g) (t : ℝ) :
    HasDerivAt (evolving p ψ)
      ((-Complex.I) • (interactionPotential p t *ᵥ evolving p ψ t)) t := by
  unfold evolving
  simpa only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] using!
    deriv_mulVec (Model.interaction_deriv p t) ψ

/-- The derivative has the two terms in the commutator, with the sign fixed
by conjugation of the bra derivative. -/
theorem deriv_mixed (p : Parameters) {X : OrbOp m g} (hX : X.IsHermitian)
    (ψ φ : State n m g) (t : ℝ) :
    HasDerivAt (fun s => pair (evolving p ψ s) (liftOne X (evolving p φ s)))
      (response p t X (evolving p ψ t) (evolving p φ t)) t := by
  have h := deriv_pair (deriv_evolving p ψ t) (deriv_liftOne (deriv_evolving p φ t) X)
  rw [pair_smul_left, map_neg, Complex.conj_I, neg_neg,
    pair_liftOne X (evolving p ψ t) ((-Complex.I) • _), hX.eq, pair_smul_right,
    neg_mul, ← sub_eq_add_neg, ← mul_sub] at h
  exact h

theorem deriv_expected (p : Parameters) {X : OrbOp m g} (hX : X.IsHermitian)
    (ψ : State n m g) (t : ℝ) :
    HasDerivAt (fun s => (pair (evolving p ψ s) (liftOne X (evolving p ψ s))).re)
      (response p t X (evolving p ψ t) (evolving p ψ t)).re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (deriv_mixed p hX ψ ψ t)

theorem continuous_free (p : Parameters) :
    Continuous (Model.free p : ℝ → Model.Op n m g) :=
  continuous_iff_continuousAt.mpr fun t => (Model.free_deriv p t).continuousAt

theorem continuous_interactionPotential (p : Parameters) :
    Continuous (interactionPotential p : ℝ → Model.Op n m g) := by
  unfold interactionPotential
  exact (((continuous_free p).comp continuous_id.neg).mul continuous_const).mul
    (continuous_free p)

theorem continuous_response (p : Parameters) (X : OrbOp m g) (ψ φ : State n m g) :
    Continuous (fun t => response p t X ψ φ) := by
  have h (v : State n m g) : Continuous (fun t => interactionPotential p t *ᵥ v) :=
    (applyTo v).continuous.comp (continuous_interactionPotential p)
  unfold response pair
  have hψ := h ψ
  have hφ := h φ
  exact continuous_const.mul
    ((continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp hψ).star.mul continuous_const).sub
      (continuous_finsetSum _ fun a _ =>
        continuous_const.mul ((continuous_apply a).comp hφ)))

end CoulombDynamics.Fermion
