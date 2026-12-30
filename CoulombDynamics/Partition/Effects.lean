module

public import CoulombDynamics.Partition.Recovery
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Active-label effects during three-call recovery

An effect is computed on the input data space. Consequently these equalities
apply to arbitrary input states and can be tensored with an untouched reference.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open scoped Matrix Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Pull the active projection back through the actual prefix. -/
def effect (P : Matrix κ κ ℂ) (V : Matrix κ ι ℂ) : Matrix ι ι ℂ :=
  Vᴴ * P * V

/-- State at the input of the second, inverse, call. -/
def beforeInverse (W : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ) : Matrix κ ι ℂ :=
  reflection B * (W * A)

/-- State at the input of the last forward call. -/
def beforeLast (W : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ) : Matrix κ ι ℂ :=
  (-reflection A) * (Wᴴ * beforeInverse W A B)

omit [DecidableEq ι] in
theorem beforeLast_output (W : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ) :
    W * beforeLast W A B = threeCalls W A B * A := by
  simp only [beforeLast, beforeInverse, threeCalls, Matrix.mul_assoc]

theorem beforeInverse_gram (W : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ)
    (hw : Wᴴ * W = 1) (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (beforeInverse W A B)ᴴ * beforeInverse W A B = 1 :=
  gram_comp _ _ (reflection_unitary B hb) (gram_comp W A hw ha)

theorem beforeLast_gram (W : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ)
    (hw : Wᴴ * W = 1) (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (beforeLast W A B)ᴴ * beforeLast W A B = 1 := by
  rw [← gram_left W _ _ hw, beforeLast_output]
  exact gram_comp _ _ (threeCalls_unitary W A B hw ha hb) ha

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem effect_preserved (W P : Matrix κ κ ℂ) (V : Matrix κ ι ℂ)
    (hw : Wᴴ * P * W = P) : effect P (W * V) = effect P V := by
  simpa only [effect, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    congrArg (fun X => Vᴴ * X * V) hw

omit [DecidableEq ι] [DecidableEq κ] in
/-- Pullback of a sum of two maps. Keeping the two mixed terms is essential
for the inverse call to have a small activation probability. -/
theorem effect_add_mul (P : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ) (L R : Matrix ι ι ℂ) :
    effect P (A * L + B * R) =
      Lᴴ * effect P A * L + Lᴴ * (Aᴴ * P * B) * R +
      (Rᴴ * (Bᴴ * P * A) * L + Rᴴ * effect P B * R) := by
  simp only [effect, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- The common active fraction of the two forward calls. -/
def forwardShare (a : ℝ) : ℝ := (2 * a)⁻¹

/-- Ideal active fraction for the inverse call. -/
def inverseShare (a : ℝ) : ℝ := (1 - a) / a

theorem inverseShare_eq (a : ℝ) (ha : 1 / 2 ≤ a) :
    inverseShare a = 2 * forwardShare a - 1 := by
  have ha' : 0 < a := by linarith
  unfold inverseShare forwardShare
  field_simp

/-- Pullback immediately before the inverse call, equation `eq:effects`. -/
theorem inverse_effect (W P : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ) (M : Matrix ι ι ℂ)
    (p : ℝ) (hp : Pᴴ = P) (hw : Wᴴ * P * W = P)
    (ha : effect P A = (p : ℂ) • 1) (hb : effect P B = (p : ℂ) • 1)
    (hoverlap : Bᴴ * W * A = (2 : ℂ)⁻¹ • M)
    (hactive : Bᴴ * P * (W * A) = (2 : ℂ)⁻¹ • M) :
    effect P (beforeInverse W A B) =
      (p : ℂ) • 1 - (1 - (p : ℂ)) • (Mᴴ * M) := by
  have hcross : (W * A)ᴴ * P * B = (2 : ℂ)⁻¹ • Mᴴ := by
    simpa [hp, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hactive
  rw [Matrix.mul_assoc] at hoverlap
  have hprefix : beforeInverse W A B = W * A * (1 : Matrix ι ι ℂ) + B * (-M) := by
    rw [beforeInverse, first_reflection _ _ M hoverlap, Matrix.mul_one, Matrix.mul_neg, sub_eq_add_neg]
  rw [hprefix, effect_add_mul, effect_preserved W P A hw, ha, hb, hcross, hactive]
  simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]
  module

/-- Pullback immediately before the last forward call, equation `eq:effects`. -/
theorem last_effect (W P : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ) (M : Matrix ι ι ℂ)
    (p : ℝ) (hp : Pᴴ = P) (hw : Wᴴ * P * W = P) (hu : Wᴴ * W = 1) (he : Aᴴ * A = 1)
    (ha : effect P A = (p : ℂ) • 1) (hb : effect P B = (p : ℂ) • 1)
    (hoverlap : Bᴴ * W * A = (2 : ℂ)⁻¹ • M)
    (hactive : Bᴴ * P * (W * A) = (2 : ℂ)⁻¹ • M) :
    effect P (beforeLast W A B) =
      (p : ℂ) • 1 + (1 - (p : ℂ)) • (Mᴴ * M * (1 - Mᴴ * M)) := by
  have hcross : (W * A)ᴴ * P * B = (2 : ℂ)⁻¹ • Mᴴ := by
    simpa [hp, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hactive
  rw [← effect_preserved W P _ hw, beforeLast_output, threeCalls_apply W A B M hu he hoverlap,
    effect_add_mul, effect_preserved W P A hw, ha, hb, hcross, hactive]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  module

end CoulombDynamics.Partition
