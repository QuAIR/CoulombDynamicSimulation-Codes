module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Pins

/-!
# One complete color operation with a bounded loan
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1800000

variable {n S w m g Q P b K M B a k h : ℕ} {σ : Type} [Fintype σ] [Address σ]
    (A : Payload n m g w σ) (D : Seed.BinaryField)

abbrev Reserves (D : Seed.BinaryField) (Q P K M w a b : ℕ) :=
  MeterPool (ZMod b) (testCost D Q P) (filterCost D Q P K w M) w a

def wireBudget (D : Seed.BinaryField) (Q P K M w c : ℕ) :=
  meterBudget M (testCost D Q P) (filterCost D Q P K w M) w c

def bitBudget (D : Seed.BinaryField) (Q P K M w c S a : ℕ) :=
  donorBits S w c (filterCost D Q P K w M) (commandCost K w M) a

def branchCost (D : Seed.BinaryField) (Q P K M w c S B a n h N : ℕ) :=
  meterCost n h N M (testCost D Q P) (filterCost D Q P K w M) w c +
    (2*Loader.cost S B (filterCost D Q P K w M) (commandCost K w M) w c + a)

variable [NeZero S] [NeZero b] (hb : b ≤ M) (z : Packed n σ → D.carrier) (i : Fin K) (j : ZMod b)
    (hm : 1 ≤ m) (hu : S ≤ n/2) (hh : h ≤ n/2) (hs : h+S ≤ n/2)
    (hp : bitBudget D Q P K M w (Fintype.card (RecordWires m g)) S a ≤ h)

namespace Payload

def loan (B : ℕ) (q : Program (Window.Array S w m g ⊕ Fin a)) :
    SeedProgram n m g (Reserves D Q P K M w (Fintype.card (RecordWires m g)) b)
      (D.Coords Q P) K :=
  metered (siteGuards D b Q P K z)
    (qualified D Q P w hb z i j ∘ packedPairs n σ)
    (recordOrder m g) ⟨0,record_positive g hm⟩ hh hu hs
    (pins ((donor_count ..).trans hp)) (A.layer D hb z i j Q P B q)

theorem loan_length (B : ℕ) (q : Program (Window.Array S w m g ⊕ Fin a)) (hq : q.length ≤ a) :
    (A.loan D hb z i j hm hu hh hs hp B q).length ≤
      branchCost D Q P K M w (Fintype.card (RecordWires m g)) S B a n h (total n σ) := by
  unfold loan
  apply (metered_length ..).trans
  rw [ZMod.card,branchCost]
  apply Nat.add_le_add
  · unfold meterCost
    gcongr
  exact (A.layer_length D hb z i j Q P B q).trans (Nat.add_le_add_left hq _)

variable {ξ T η : ℝ}

theorem loan_clean (hd : b < 2^D.digits) (hw : total n σ < 2^w) (hQ : 1 ≤ Q)
    (hz : 64*Q*b ≤ total n σ) (hξ : 0 ≤ ξ) (hg : Bounded (4*total n σ) P ξ T A.G)
    {q : Program (Window.Array S w m g ⊕ Fin a)} (ha : A.Runs q Q P ξ T η)
    (hS : 2*total n σ/b ≤ S) (hB : total n σ ≤ B*S) (hk : 2*k ≤ n) (hl : h+S ≤ k) :
    Clean (seeded (Reserves D Q P K M w (Fintype.card (RecordWires m g)) b)
        (recordCode m g) (tagCode (D.Coords Q P) K) (fun _ => Equiv.refl (Fin n)))
      (SeedPaired (pairs (2*(n/2-k)) (show 2*(n/2-k)+2*k ≤ n by omega)))
      (A.loan D hb z i j hm hu hh hs hp B q)
      (blockDiagonal (oneColor D Q P z i T A.G j)) η := by
  have hn := (Indexed.boundary n σ).trans_lt hw
  obtain ⟨F,hF,hq⟩ := A.layer_clean D hb z i j hd hw hQ hz hξ hg ha hS hu hB hn
  exact metered_clean _ _ _ _ _ _ _ _ _ _ hn hk hl
    (fun r => (qualified_bound D hb hd hw hz z i j r (packedPairs n σ)).trans hS)
    hF hq

end Payload
end CoulombDynamics.Workspace.Borrow
