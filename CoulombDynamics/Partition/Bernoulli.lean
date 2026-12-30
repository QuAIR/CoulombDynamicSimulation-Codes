module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Scalar exponential moment used for active-width bounds

The Bernoulli law supplies only a scalar majorant for the operator moment.
There is no independence assumption on the actual active labels.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open ProbabilityTheory MeasureTheory Real

/-- Hoeffding's lemma specialized to a weighted Bernoulli variable. -/
theorem bernoulli_bound (p x : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    1 + (exp x - 1) * p ≤ exp (p * x + x ^ 2 / 8) := by
  let q : unitInterval := ⟨p, hp, hp'⟩
  let μ := bernoulliMeasure true false q
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have hm : AEMeasurable X μ := (measurable_of_finite X).aemeasurable
  have hb : ∀ᵐ b ∂μ, X b ∈ Set.Icc 0 1 := Filter.Eventually.of_forall fun b => by
    cases b <;> simp [X]
  have h := (hasSubgaussianMGF_of_mem_Icc hm hb).mgf_le x
  have hmean : ∫ b, X b ∂μ = p := by
    rw [show μ = bernoulliMeasure true false q from rfl, integral_bernoulliMeasure]
    simp [q, X]
  rw [mgf, hmean, show μ = bernoulliMeasure true false q from rfl,
    integral_bernoulliMeasure] at h
  simp [X, q] at h
  have h1 := mul_le_mul_of_nonneg_right h (exp_pos (p * x)).le
  rw [add_mul, mul_assoc, mul_assoc, ← exp_add, ← exp_add, ← exp_add] at h1
  convert h1 using 1 <;> ring_nf
  simp
  ring

/-- Split the quadratic penalty over items bounded by a common width. -/
theorem bernoulli_width_bound (p t w u : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hw : u ≤ w) :
    1 + (exp (t * u) - 1) * p ≤ exp ((t * p + t ^ 2 * w / 8) * u) := by
  refine (bernoulli_bound p (t * u) hp hp').trans (exp_le_exp.mpr ?_)
  nlinarith [mul_nonneg (sq_nonneg t) (mul_nonneg hu (sub_nonneg.mpr hw))]

/-- Evaluate the optimized exponential Markov bound without asymptotic notation. -/
theorem capacity_exponent (p h δ S w : ℝ) (hw : 0 < w) :
    let t := 4 * (δ - h) / w;
    -(t * ((p + δ) * S)) + (t * (p + h) + t ^ 2 * w / 8) * S =
      -2 * (δ - h) ^ 2 * S / w := by
  dsimp only
  field_simp
  ring

end CoulombDynamics.Partition
