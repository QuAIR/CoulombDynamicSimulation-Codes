module

public import CoulombDynamics.Fermion.Pictures

/-!
# Translating the center of a determinant

Conjugating an individual transfer by a spatial translation multiplies
it by a scalar character. The two characters in a pair contribution
cancel. A fixed-source contribution retains its character.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate
open CoulombDynamics.Model (Parameters Lattice Record idx singleShift phase orbitalPhase)

namespace CoulombDynamics.Fermion

variable {n m g k : ℕ}

/-- Common position translation in fractional coordinates. -/
def translate (y : Fin 3 → ℝ) (f : Record m g → ℂ) (x : Record m g) : ℂ :=
  phase (idx x.1) y * f x

@[simp] theorem translate_zero (y : Fin 3 → ℝ) : translate y (0 : Record m g → ℂ) = 0 := by
  ext
  simp [translate]

theorem translate_pair (y : Fin 3 → ℝ) (f w : Record m g → ℂ) :
    pair (translate y f) (translate y w) = pair f w := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : conj (phase (idx x.1) y) * phase (idx x.1) y = 1 := by
    rw [← Model.phase_neg, ← phase_add, neg_add_cancel, phase_zero]
  rw [translate, translate, map_mul]
  linear_combination conj (f x) * w x * h

theorem translate_orthonormal {u : Fin n → Record m g → ℂ}
    (hu : OrthonormalList u) (y : Fin 3 → ℝ) :
    OrthonormalList (fun i => translate y (u i)) := by
  unfold OrthonormalList
  ext
  rw [gram_apply, translate_pair, hu.pair_eq, Matrix.one_apply]

theorem transfer_expansion (p : Parameters) (t : ℝ) (v : Lattice) (x z : Record m g → ℂ) :
    transferElement p t v x z = ∑ a, ∑ b, conj (x a) *
      (orbitalPhase p (-t) a * singleShift v a b * orbitalPhase p t b * z b) := by
  simp only [transferElement, pair, mulVec, dotProduct, rotateOp_apply, Finset.mul_sum]

theorem translated_transfer (p : Parameters) (t : ℝ) (v : Lattice) (y : Fin 3 → ℝ)
    (x z : Record m g → ℂ) :
    transferElement p t v (translate y x) (translate y z) =
      phase (-v) y * transferElement p t v x z := by
  simp only [transfer_expansion, Finset.mul_sum, translate, map_mul, Model.singleShift_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split
  · rename_i h
    have he : conj (phase (idx a.1) y) * phase (idx b.1) y = phase (-v) y := by
      rw [← Model.phase_neg, ← phase_add, h.2]
      congr 1
      abel
    rw [← he]
    ring
  simp

theorem translated_collision (p : Parameters) (t : ℝ) (y : Fin 3 → ℝ)
    (x w z : Record m g → ℂ) :
    collision p t (translate y x) (translate y w) (translate y z) = collision p t x w z := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz : phase (-idx a) y * phase (idx a) y = 1 := by
    rw [← phase_add, neg_add_cancel, phase_zero]
  simp only [translated_transfer, neg_neg]
  congr 1
  rw [mul_mul_mul_comm, hz, one_mul, mul_mul_mul_comm (phase _ _) _ (phase _ _) _, hz, one_mul]

theorem source_expansion (p : Parameters) (t : ℝ) (x z : Record m g → ℂ) :
    fixedContribution p t x z = ∑ a, (p.charge a : ℂ) *
      ∑ r : Model.Momentum (2*m), potentialCoeff p (p.position a) (idx r) *
        transferElement p t (idx r) x z := by
  simp only [fixedContribution, potential, convolution, rotateOp, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Matrix.sum_mulVec,
    Matrix.smul_mulVec, pair_sum_right, pair_smul_right, transferElement]

/-- The longitudinal grid needed to remove fixed sources. -/
def center {d : ℕ} (a : Fin d) (i : Fin 3) : ℝ :=
  if i = 0 then (a.val : ℝ) / d else 0

theorem phase_center {d : ℕ} (v : Lattice) (a : Fin d) :
    phase v (center a) = rootPhase (v 0) a := by
  simp [phase, center, rootPhase]

theorem longitudinal_cancellation (p : Parameters) (t : ℝ) (d : ℕ)
    (x z : Record m g → ℂ)
    (h : ∀ v, transferElement p t v x z ≠ 0 → v 0 ≠ 0 ∧ (v 0).natAbs < d) :
    ∑ a : Fin d, fixedContribution p t (translate (center a) x) (translate (center a) z) = 0 := by
  simp only [source_expansion, translated_transfer]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
  by_cases hz : transferElement p t (idx r) x z = 0
  · simp [hz]
  have h₁ := h (idx r) hz
  have h₂ : (-idx r) 0 ≠ 0 := neg_ne_zero.mpr h₁.1
  have h₃ : ((-idx r) 0).natAbs < d := by simpa using h₁.2
  simp only [phase_center, ← Finset.mul_sum, ← Finset.sum_mul, rootPhase_sum _ h₂ h₃,
    zero_mul, mul_zero]

end CoulombDynamics.Fermion
