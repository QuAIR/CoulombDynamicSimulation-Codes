module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Signals

/-!
# Returning all signal and reflection bits to the workspace

The data fields are the original complete-record fields in their
original order. Neither reflection bits nor the seed remain visible
after a successful ideal call.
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

abbrev FinishPool (A S : Type) [Fintype S] [Address S] (K : ℕ) :=
  A ⊕ SignalPlan.Signal S K ⊕ SignalPlan.Work S K

variable {A D S α : Type} {n m g k K : ℕ} [Fintype S] [Address S]

def finishAt (n : ℕ) (D A S : Type) [Fintype S] [Address S] (K : ℕ) :
    SignalPlan.Bank (Wires n D A) S K ↪ Wires n D (FinishPool A S K) where
  toFun
    | .inl (.inl (.inl (.inl (.inl (.inl i))))) => .inl i
    | .inl (.inl (.inl (.inl (.inl (.inr i))))) => .inr (.inl i)
    | .inl (.inl (.inl (.inl (.inr i)))) => .inr (.inr (.inl (.inl (.inl (.inl i)))))
    | .inl (.inl (.inl (.inr i))) => .inr (.inr (.inl (.inl (.inl (.inr i)))))
    | .inl (.inl (.inr i)) => .inr (.inr (.inl (.inl (.inr i))))
    | .inl (.inr i) => .inr (.inr (.inl (.inr i)))
    | .inr i => .inr (.inr (.inr i))
  inj' := by
    rintro ((((((i|i)|i)|i)|i)|i)|i) ((((((j|j)|j)|j)|j)|j)|j) h <;> simp_all

theorem finish_embedding (n : ℕ) (c : α ↪ Bits D) (A S : Type) [Fintype S] [Address S] (K : ℕ) :
    (SignalPlan.cleanBlank (initial n A c) S K).trans (extendBits (finishAt n D A S K)) =
      initial n (FinishPool A S K) c := by
  apply Function.Embedding.ext
  intro x
  apply bits_ext (finishAt n D A S K)
  · rw [Function.Embedding.trans_apply,extendBits_comp]
    funext i
    rcases i with (((((i|i)|i)|i)|i)|i)|i <;> rfl
  rw [Function.Embedding.trans_apply,rest_extendBits]
  funext i
  obtain ⟨i,hi⟩ := i
  rcases i with i|i
  · exact False.elim (hi ⟨.inl (.inl (.inl (.inl (.inl (.inl i))))),rfl⟩)
  rfl

theorem finish_count (A S : Type) [Fintype A] [Fintype S] [Address S] (K : ℕ) :
    Fintype.card (FinishPool A S K) = Fintype.card A + 2 * (Fintype.card S + K) + 7 := by
  rw [Fintype.card_sum,Fintype.card_sum,SignalPlan.work_count,SignalPlan.signal_count]
  omega

variable [Fintype A] [DecidableEq A] [DecidableEq S]

theorem finish_clean (p : Fin k × Bool ↪ Fin n)
    {q : Program (SignalPlan.Bank (Wires n (RecordWires m g) A) S K)} {U : Op n m g} {η : ℝ}
    (h : ‖(Program.eval q * encode (SignalPlan.cleanBlank (legal n m g A) S K) -
      encode (SignalPlan.cleanBlank (legal n m g A) S K) * U) * pairedProjector p m g‖ ≤ η) :
    Clean (legal n m g (FinishPool A S K)) (Paired p)
      (Program.onWires (finishAt n _ A S K) q) U η := by
  have hc : Clean (SignalPlan.cleanBlank (legal n m g A) S K) (Paired p) q U η := by
    intro ψ hψ
    rw [residual_eq]
    have hh := Matrix.l2_opNorm_mulVec ((Program.eval q *
      encode (SignalPlan.cleanBlank (legal n m g A) S K) -
      encode (SignalPlan.cleanBlank (legal n m g A) S K) * U) * pairedProjector p m g) ψ
    rw [← Matrix.mulVec_mulVec,pairedProjector_fixed _ hψ] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right h (Fermion.ampNorm_nonneg _))
  have hh := hc.onWires (finishAt n _ A S K)
  unfold legal at hh ⊢
  rwa [finish_embedding] at hh

end CoulombDynamics.Workspace.Borrow
