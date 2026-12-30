module

public import CoulombDynamics.Fermion.Potential
public import CoulombDynamics.Model.Picture

/-!
# One-particle free rotations

The free evolution on all records factors into one-particle phases. This
identifies the conjugated local tests in the interaction picture and shows
that the free dynamics preserves the packet support estimate.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator
open CoulombDynamics.Model (Parameters Record Config free orbitalPhase)

namespace CoulombDynamics.Fermion

variable {n m g : ℕ}

def rotation (p : Parameters) (t : ℝ) : OrbOp m g :=
  diagonal (orbitalPhase p t)

/-- Conjugation of an observable by the free evolution. -/
def rotateOp (p : Parameters) (t : ℝ) (X : OrbOp m g) : OrbOp m g :=
  rotation p (-t) * X * rotation p t

theorem phase_star (p : Parameters) (t : ℝ) (x : Record m g) :
    conj (orbitalPhase p t x) = orbitalPhase p (-t) x := by
  rw [orbitalPhase, orbitalPhase, ← Complex.exp_conj]
  simp

theorem phase_mul_inverse (p : Parameters) (t : ℝ) (x : Record m g) :
    orbitalPhase p (-t) x * orbitalPhase p t x = 1 := by
  rw [orbitalPhase, orbitalPhase, ← Complex.exp_add]
  simp

theorem rotation_star (p : Parameters) (t : ℝ) : (rotation p t : OrbOp m g)ᴴ = rotation p (-t) := by
  ext x y
  by_cases h : x = y <;> simp [rotation, phase_star, h, Ne.symm]

theorem rotation_unitary (p : Parameters) (t : ℝ) :
    (rotation p t : OrbOp m g) ∈ unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change (rotation p t : OrbOp m g) * (rotation p t)ᴴ = 1
  rw [rotation_star, rotation, rotation, Matrix.diagonal_mul_diagonal]
  have he : (fun x : Record m g => orbitalPhase p t x * orbitalPhase p (-t) x) =
      (fun _ => (1 : ℂ)) := by
    funext x
    rw [mul_comm, phase_mul_inverse]
  rw [he]
  exact Matrix.diagonal_one

theorem rotation_vec (p : Parameters) (t : ℝ) (v : Record m g → ℂ) (x : Record m g) :
    (rotation p t *ᵥ v) x = orbitalPhase p t x * v x := by
  simp [rotation, mulVec, dotProduct, Matrix.diagonal_apply]

theorem rotateOp_apply (p : Parameters) (t : ℝ) (X : OrbOp m g) (x y : Record m g) :
    rotateOp p t X x y = orbitalPhase p (-t) x * X x y * orbitalPhase p t y := by
  simp [rotateOp, rotation, diagonal_mul, mul_diagonal]

theorem rotateOp_outer (p : Parameters) (t : ℝ) (v w : Record m g → ℂ) :
    rotateOp p t (outer v w) = outer (rotation p (-t) *ᵥ v) (rotation p (-t) *ᵥ w) := by
  ext
  simp [rotateOp_apply, outer_apply, rotation_vec, phase_star]
  ring

theorem rotateOp_norm (p : Parameters) (t : ℝ) (X : OrbOp m g) (hX : ‖X‖ ≤ 1) :
    ‖rotateOp p t X‖ ≤ 1 := by
  have h (s : ℝ) : ‖(rotation p s : OrbOp m g)‖ ≤ 1 := by
    rw [rotation, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
    simp [orbitalPhase, Complex.norm_exp]
  have ht : ‖rotation p (-t) * X‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hX).trans (h _))
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (h _)).trans ht)

theorem rotateOp_hermitian (p : Parameters) (t : ℝ) {X : OrbOp m g} (hX : X.IsHermitian) :
    (rotateOp p t X).IsHermitian := by
  rw [IsHermitian, rotateOp, conjTranspose_mul, conjTranspose_mul, hX.eq,
    rotation_star, rotation_star, neg_neg, mul_assoc]

theorem phase_replace (p : Parameters) (t : ℝ) (x : Config n m g) (i : Fin n) (a : Record m g) :
    (∏ j, orbitalPhase p (-t) (x j)) *
      (∏ j, orbitalPhase p t (Function.update x i a j)) =
    orbitalPhase p (-t) (x i) * orbitalPhase p t a := by
  rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  suffices (∏ j ∈ Finset.univ.erase i,
      orbitalPhase p (-t) (x j) * orbitalPhase p t (Function.update x i a j)) = 1 by
    rw [this, mul_one]
  refine Finset.prod_eq_one fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1, phase_mul_inverse]

theorem free_vec (p : Parameters) (t : ℝ) (ψ : Config n m g → ℂ) (x : Config n m g) :
    (free p t *ᵥ ψ) x = (∏ i, orbitalPhase p t (x i)) * ψ x := by
  simp [Model.free_diagonal, mulVec, dotProduct, Matrix.diagonal_apply]

theorem free_slot (p : Parameters) (t : ℝ) (i : Fin n) (X : OrbOp m g)
    (ψ : Config n m g → ℂ) :
    free p (-t) *ᵥ slot i X (free p t *ᵥ ψ) = slot i (rotateOp p t X) ψ := by
  funext x
  simp only [free_vec, slot, Finset.mul_sum, rotateOp_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm _ (X (x i) a), ← mul_assoc _ (∏ j, orbitalPhase p t _),
    phase_replace]
  ring

theorem free_liftOne (p : Parameters) (t : ℝ) (X : OrbOp m g) (ψ : Config n m g → ℂ) :
    free p (-t) *ᵥ liftOne X (free p t *ᵥ ψ) = liftOne (rotateOp p t X) ψ := by
  simp only [liftOne, Matrix.mulVec_sum, free_slot]

theorem free_cancel (p : Parameters) (t : ℝ) (ψ : Config n m g → ℂ) :
    free p (-t) *ᵥ (free p t *ᵥ ψ) = ψ := by
  rw [Matrix.mulVec_mulVec, ← Model.free_add, neg_add_cancel, Model.free_zero, one_mulVec]

theorem Narrow.rotation {W : ℕ} {v : Record m g → ℂ} (h : Narrow W v)
    (p : Parameters) (t : ℝ) : Narrow W (rotation p t *ᵥ v) := by
  obtain ⟨s, hs, hv⟩ := h
  exact ⟨s, hs, fun i hi => by rw [rotation_vec, hv i hi, mul_zero]⟩

theorem IsFrame.rotation {κ : Type*} [Fintype κ] {Y : κ → Record m g → ℂ}
    (h : IsFrame Y) (p : Parameters) (t : ℝ) :
    IsFrame (fun k => rotation p (-t) *ᵥ Y k) := by
  unfold IsFrame at *
  simp only [← rotateOp_outer, rotateOp, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [h, mul_one, ← rotation_star]
  exact (rotation_unitary p t).1

/-- Uniform high- and low-frequency bound on the range of a testing projector. -/
theorem potential_hsSq {κ : Type*} [Fintype κ] [DecidableEq κ] {W : ℕ}
    (p : Parameters) (y : Fin 3 → ℝ) (t : ℝ) {u : κ → Record m g → ℂ}
    (hu : OrthonormalList u) (hn : ∀ k, Narrow W (u k)) (hW : 0 < W)
    (hc : Fintype.card κ ≤ n) :
    hsSq (rotateOp p t (potential p y) * projector u) ≤ n * (34 * W / p.side) ^ 2 := by
  rw [hsSq_mul_projector hu]
  calc
    _ ≤ ∑ _ : κ, (34 * (W : ℝ) / p.side) ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [rotateOp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        mass_unitary (rotation_unitary _ _), ← ampNorm_sq]
      apply pow_le_pow_left₀ (ampNorm_nonneg _)
      refine ((hn k).rotation p t).potential_norm ?_ _ _ hW
      rw [mass_unitary (rotation_unitary _ _)]
      exact mass_of_pair (by simp [hu.pair_eq])
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)

end CoulombDynamics.Fermion
