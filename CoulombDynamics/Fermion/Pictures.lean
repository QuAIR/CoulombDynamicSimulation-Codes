module

public import CoulombDynamics.Fermion.Detector

/-!
# Identical cut tests in both pictures

The interaction-picture step at a general start time is a freely rotated
copy of the step from time zero. In the laboratory picture the same
observable is rotated at both ends, and its initial expectation still
vanishes because the companion supports are disjoint.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open CoulombDynamics.Model (Parameters Picture free step)

namespace CoulombDynamics.Fermion

variable {n m g k W C : ℕ}

def inputOffset (b : Picture) (t : ℝ) : ℝ :=
  match b with
  | .laboratory => 0
  | .interaction => -t

def outputOffset (b : Picture) (t h : ℝ) : ℝ :=
  match b with
  | .laboratory => h
  | .interaction => -t

theorem offset_step (b : Picture) (p : Parameters) (t h : ℝ) (ψ : State n m g) :
    step b p t h *ᵥ (free p (inputOffset b t) *ᵥ ψ) =
      free p (outputOffset b t h) *ᵥ evolving p ψ h := by
  cases b
  · simp only [inputOffset, outputOffset, Model.step_laboratory, Model.free_zero,
      one_mulVec, evolving, Model.interaction, ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec (M := free p h), ← Model.free_add,
      add_neg_cancel, Model.free_zero, one_mulVec]
  · simp only [inputOffset, outputOffset, Model.step_interaction, evolving, Model.interaction,
      Matrix.mulVec_mulVec]
    rw [mul_assoc _ (free p t), ← Model.free_add, add_neg_cancel, Model.free_zero, mul_one,
      ← mul_assoc, ← Model.free_add, neg_add]

theorem rotateOp_state (p : Parameters) (s : ℝ) (X : OrbOp m g) (ψ : State n m g) :
    liftOne (rotateOp p (-s) X) (free p s *ᵥ ψ) = free p s *ᵥ liftOne X ψ := by
  rw [← free_liftOne, free_cancel, neg_neg]

theorem rotateOp_expected (p : Parameters) (s : ℝ) (X : OrbOp m g) (ψ : State n m g) :
    pair (free p s *ᵥ ψ) (liftOne (rotateOp p (-s) X) (free p s *ᵥ ψ)) =
      pair ψ (liftOne X ψ) := by
  rw [rotateOp_state, pair_unitary (Model.free_unitary p s)]

namespace Companions

variable (D : Companions n m g k)

def startState (b : Picture) (p : Parameters) (t : ℝ) : State n m g :=
  free p (inputOffset b t) *ᵥ slater D.occ

def testObservable (b : Picture) (p : Parameters) (t h : ℝ) : OrbOp m g :=
  rotateOp p (-(outputOffset b t h)) D.observable

theorem start_alt (b : Picture) (p : Parameters) (t : ℝ) :
    Alternating (D.startState b p t) :=
  Model.preserves_fermions (fun σ => Model.permOp_free p σ _) (slater_alternating D.occ)

theorem start_unit (b : Picture) (p : Parameters) (t : ℝ) :
    pair (D.startState b p t) (D.startState b p t) = 1 := by
  rw [startState, pair_unitary (Model.free_unitary _ _), D.normalized.slater_unit]

theorem start_zero (b : Picture) (p : Parameters) (t h : ℝ) :
    pair (D.startState b p t) (liftOne (D.testObservable b p t h) (D.startState b p t)) = 0 := by
  cases b
  · simp only [startState, testObservable, inputOffset, outputOffset, Model.free_zero, one_mulVec]
    exact D.free_mean_zero p _
  · simp only [startState, testObservable, inputOffset, outputOffset]
    rw [rotateOp_expected, D.mean_zero]

theorem start_second (b : Picture) (p : Parameters) (t h : ℝ) :
    mass (liftOne (D.testObservable b p t h) (D.startState b p t)) ≤ n := by
  cases b
  · simp only [startState, testObservable, inputOffset, outputOffset, Model.free_zero, one_mulVec]
    rw [← ampNorm_sq]
    simpa only [Fintype.card_fin] using! D.normalized.slater_second_moment _
      (rotateOp_norm p (-h) D.observable D.observable_norm) (D.free_mean_zero p (-h))
  · simp only [startState, testObservable, inputOffset, outputOffset]
    rw [rotateOp_state, mass_unitary (Model.free_unitary _ _)]
    exact D.detector_variance

theorem end_mean (b : Picture) (p : Parameters) (t h : ℝ) :
    orbitalMean (D.testObservable b p t h) (step b p t h *ᵥ D.startState b p t) =
      orbitalMean D.observable (evolving p (slater D.occ) h) := by
  rw [orbitalMean, startState, testObservable, offset_step, rotateOp_expected]
  rfl

theorem end_second (b : Picture) {p : Parameters} (t : ℝ) (hd : D.Fits W)
    (hp : p.Admissible n C) (hW : 0 < W) {h : ℝ} (hh : 0 ≤ h) :
    mass (liftOne (D.testObservable b p t h) (step b p t h *ᵥ D.startState b p t)) ≤
      (Real.sqrt n + 2 * responseScale p n C W * h) ^ 2 := by
  rw [startState, testObservable, offset_step, rotateOp_state, mass_unitary (Model.free_unitary _ _)]
  exact D.detector_second hd hp hW hh

end Companions

end CoulombDynamics.Fermion
