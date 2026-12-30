module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Signals

/-!
# A complete routed call on the physical interpolation register
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open CoulombDynamics.Partition
open CoulombDynamics.Model (Config Op)
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000

variable {α β W A S : Type} {n m g k K : ℕ}

theorem norm_mul_relabel [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype W] (M : Matrix W β ℂ) (e : α ≃ β) :
    ‖M * encode e.toEmbedding‖ = ‖M‖ := by
  classical
  have he : (encode e.toEmbedding)ᴴ = encode e.symm.toEmbedding := by
    ext x y
    simp [Equiv.eq_symm_apply,eq_comm]
  rw [← Matrix.l2_opNorm_conjTranspose (M * _),Matrix.conjTranspose_mul,he,
    norm_mul_isometry _ _ (encode_isometry _),Matrix.l2_opNorm_conjTranspose]

variable [Fintype S] [Address S] [DecidableEq S] [Fintype A] [DecidableEq A]

def bundle (n m g : ℕ) (A S : Type) [Fintype S] [Address S] [DecidableEq A] [DecidableEq S] (K : ℕ)
    (q : Program (Wires n (RecordWires m g) (SignalPlan.Signal S K ⊕ A))) :
    Timed (SignalPlan.Bank (Wires n (RecordWires m g) A) S K) :=
  Timed.sequential (Program.onWires (signalAt n _ A S K) q)

omit [Fintype A] in
theorem bundle_length (q : Program (Wires n (RecordWires m g) (SignalPlan.Signal S K ⊕ A))) :
    (bundle n m g A S K q).gates.length = q.length :=
  Program.length_onWires ..

theorem bundle_mask (p : Fin k × Bool ↪ Fin n)
    {q : Program (Wires n (RecordWires m g) (SignalPlan.Signal S K ⊕ A))}
    {U : Fin K → Bits S → Op n m g} {η : ℝ}
    (hc : Clean (seeded A (recordCode m g) (tagCode S K) (fun _ => Equiv.refl (Fin n)))
      (SeedPaired p) q (blockDiagonal (taggedChoice U)) η) (hη : 0 ≤ η) :
    ‖(Program.eval (bundle n m g A S K q).gates *
        encode (SignalPlan.cleanJoint (legal n m g A) S K) -
      encode (SignalPlan.cleanJoint (legal n m g A) S K) * SignalPlan.plain U) *
      SignalPlan.mask (pairedProjector p m g) S K‖ ≤ η := by
  have h := hc.onWires (signalAt n (RecordWires m g) A S K)
  rw [signal_embedding] at h
  have hh := seedPaired_operator p h hη
  rw [encode_trans] at hh
  rw [← norm_mul_relabel _ (signalOrder (Config n m g) S K),Matrix.mul_assoc,
    mask_intertwine,← Matrix.mul_assoc,Matrix.sub_mul,
    Matrix.mul_assoc _ _ (encode (signalOrder _ _ _).toEmbedding),
    Matrix.mul_assoc _ (SignalPlan.plain U),choice_intertwine,← Matrix.mul_assoc _ _ (blockDiagonal _)]
  exact hh

end CoulombDynamics.Workspace.Borrow
