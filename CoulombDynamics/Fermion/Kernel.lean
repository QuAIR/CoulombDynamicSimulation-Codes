module

public import CoulombDynamics.Fermion.FreeRotation

/-!
# Exact interaction-picture Coulomb kernels

A two-electron edge is a finite-frame test with the other electron as
the center of a one-body Coulomb potential. A fixed source gives the same
potential without conditioning. Transfer, spin and normalization factors
are inherited from the original Hamiltonian.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open CoulombDynamics.Model (Parameters Record Config Momentum idx weight phase singleShift free)

namespace CoulombDynamics.Fermion

variable {n m g : ℕ}

abbrev FrameLabel (m g : ℕ) := Grid (4*m+1) × Fin g

def freeFrame (p : Parameters) (t : ℝ) (k : FrameLabel m g) : Record m g → ℂ :=
  rotation p (-t) *ᵥ positionFrame m g k

theorem freeFrame_identity (p : Parameters) (t : ℝ) (m g : ℕ) :
    IsFrame (freeFrame (m := m) (g := g) p t) :=
  (isFrame_positionFrame m g).rotation p t

def rotatedPotential (p : Parameters) (t : ℝ) (k : FrameLabel m g) : OrbOp m g :=
  rotateOp p t (potential p (gridPoint k.1))

def edge (p : Parameters) (t : ℝ) (i j : Fin n) (ψ : Config n m g → ℂ) :=
  free p (-t) *ᵥ (Model.pair p i j *ᵥ (free p t *ᵥ ψ))

def nucleus (p : Parameters) (t : ℝ) (i : Fin n) (ψ : Config n m g → ℂ) :=
  free p (-t) *ᵥ (Model.nuclear p i *ᵥ (free p t *ᵥ ψ))

theorem transfer_bound (r : Momentum (2*m)) (i : Fin 3) : (idx r i).natAbs ≤ 2*m := by
  have hl := Model.idx_lower r i
  have hu := Model.idx_upper r i
  omega

theorem pair_frame (p : Parameters) {i j : Fin n} (hij : i ≠ j) (ψ : Config n m g → ℂ) :
    Model.pair p i j *ᵥ ψ =
      frameTest i j (positionFrame m g) (fun k => potential p (gridPoint k.1)) ψ := by
  simp only [Model.pair, Model.pairTerm, Matrix.sum_mulVec, smul_mulVec,
    Model.shift_pair_mulVec i j hij, frameTest, potential, convolution, slot_sum_op,
    slot_smul_op, potentialCoeff]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← phase_frame_operator _ (transfer_bound r), slot_sum_op, slot_sum,
    Finset.smul_sum]
  simp only [slot_smul_op, slot_smul, mul_smul]

theorem nuclear_frame (p : Parameters) (i : Fin n) (ψ : Config n m g → ℂ) :
    Model.nuclear p i *ᵥ ψ =
      ∑ a, (p.charge a : ℂ) • slot i (potential p (p.position a)) ψ := by
  simp only [Model.nuclear, Model.nuclearTerm, Model.sourceCoeff, Matrix.sum_mulVec,
    smul_mulVec, Model.shift_kick_mulVec, Finset.mul_sum, Finset.sum_smul, potential,
    convolution, slot_sum_op, slot_smul_op, potentialCoeff, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_smul, mul_left_comm]

theorem free_slots (p : Parameters) (t : ℝ) (i j : Fin n) (X Y : OrbOp m g)
    (ψ : Config n m g → ℂ) :
    free p (-t) *ᵥ slot i X (slot j Y (free p t *ᵥ ψ)) =
      slot i (rotateOp p t X) (slot j (rotateOp p t Y) ψ) := by
  rw [← free_slot p t j, ← free_slot p t i, Matrix.mulVec_mulVec (M := free p t),
    ← Model.free_add, add_neg_cancel, Model.free_zero, Matrix.one_mulVec]

theorem edge_frame (p : Parameters) (t : ℝ) {i j : Fin n} (hij : i ≠ j)
    (ψ : Config n m g → ℂ) :
    edge p t i j ψ = frameTest i j (freeFrame p t) (rotatedPotential p t) ψ := by
  simp only [edge, pair_frame p hij, frameTest, Matrix.mulVec_sum, free_slots,
    rotateOp_outer, freeFrame, rotatedPotential]

theorem edge_transfer (p : Parameters) (t : ℝ) {i j : Fin n} (hij : i ≠ j)
    (ψ : Config n m g → ℂ) :
    edge p t i j ψ =
      ∑ r : Momentum (2*m), (weight p (idx r) : ℂ) •
        slot i (rotateOp p t (singleShift (idx r)))
          (slot j (rotateOp p t (singleShift (-idx r))) ψ) := by
  simp only [edge, Model.pair, Model.pairTerm, Matrix.sum_mulVec, smul_mulVec,
    Model.shift_pair_mulVec i j hij, Matrix.mulVec_sum, Matrix.mulVec_smul, free_slots]

theorem nucleus_frame (p : Parameters) (t : ℝ) (i : Fin n) (ψ : Config n m g → ℂ) :
    nucleus p t i ψ =
      ∑ a, (p.charge a : ℂ) • slot i (rotateOp p t (potential p (p.position a))) ψ := by
  simp only [nucleus, nuclear_frame, Matrix.mulVec_sum, Matrix.mulVec_smul, free_slot]

theorem edge_slot (p : Parameters) (t : ℝ) {i j : Fin n} (hij : i ≠ j) (X : OrbOp m g)
    (ψ : Config n m g → ℂ) :
    edge p t i j (slot i X ψ) =
      frameTest i j (freeFrame p t) (fun k => rotatedPotential p t k * X) ψ := by
  simp only [edge_frame p t hij, frameTest, slot_comm (Ne.symm hij) _ X, slot_mul]

theorem edge_swap (p : Parameters) (t : ℝ) (i j : Fin n) (ψ : Config n m g → ℂ) :
    edge p t i j ψ = edge p t j i ψ := by
  rw [edge, Model.pair_symm, edge]

theorem interaction_expand (p : Parameters) (t : ℝ) (ψ : Config n m g → ℂ) :
    Model.interactionPotential p t *ᵥ ψ =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then edge p t i j ψ else 0) -
      ∑ i : Fin n, nucleus p t i ψ := by
  simp only [Model.interactionPotential, ← Matrix.mulVec_mulVec, Model.V, Model.electron,
    Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.sum_mulVec, Matrix.mulVec_sum,
    edge, nucleus]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [h]

end CoulombDynamics.Fermion
