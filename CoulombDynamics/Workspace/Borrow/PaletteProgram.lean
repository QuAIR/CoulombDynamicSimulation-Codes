module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.ColorProgram
public import CoulombDynamics.Workspace.Borrow.Run

/-!
# A common register layout for the whole outer palette

All colors and all interpolation nodes use the same program for the
tree below the root. Only the control predicates and measured counts
vary from one call to the next.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1800000

variable {n S w m g Q P b K M B a k h q : ℕ} {σ : Type} [Fintype σ] [Address σ]
    (A : Payload n m g w σ) (D : Seed.BinaryField)

def room (D : Seed.BinaryField) (Q P K w c : ℕ) [NeZero b] (hb : b ≤ M) :
    Reserves D Q P K M w c b ↪ Fin (wireBudget D Q P K M w c) :=
  position _ _ (meterBound (by rwa [ZMod.card] : Fintype.card (ZMod b) ≤ M) _ _ _ _)

abbrev motor (D : Seed.BinaryField) (Q q B w m g : ℕ) :=
  Fin (wireBudget D Q (q+1) (innerCount Q) (outerColors B Q) w
    (Fintype.card (RecordWires m g)))

def borrowSize (D : Seed.BinaryField) (Q q B w m g S a : ℕ) :=
  bitBudget D Q (q+1) (innerCount Q) (outerColors B Q) w
    (Fintype.card (RecordWires m g)) S a

def loanLength (D : Seed.BinaryField) (Q q B w m g S a n h N : ℕ) :=
  branchCost D Q (q+1) (innerCount Q) (outerColors B Q) w
    (Fintype.card (RecordWires m g)) S B a n h N

namespace Payload

variable [NeZero S] [NeZero B] (hB : 64 ≤ B) (z : Packed n σ → D.carrier)
    (hm : 1 ≤ m) (hu : S ≤ n/2) (hh : h ≤ n/2) (hs : h+S ≤ n/2)
    (hp : borrowSize D Q q B w m g S a ≤ h)
    (p : Program (Window.Array S w m g ⊕ Fin a))

def plan : Plan D Q B q n m g (motor D Q q B w m g) :=
  fun i j =>
    let hb : colorNode B 64 i.val ≤ outerColors B Q := peak_le (by omega) (by decide) i
    Program.onWires (growAt n (RecordWires m g) _
      (room D Q (q+1) (innerCount Q) w _ hb))
      (A.loan D hb z i j hm hu hh hs hp B p)

theorem plan_length (hl : p.length ≤ a) (i : Fin (innerCount Q)) (j : ZMod (colorNode B 64 i.val)) :
    (A.plan D hB z hm hu hh hs hp p i j).length ≤ loanLength D Q q B w m g S a n h (total n σ) := by
  rw [plan,Program.length_onWires]
  exact A.loan_length D _ z i j hm hu hh hs hp B p hl

variable {ξ T η : ℝ} {p}

theorem plan_clean (hd : outerColors B Q < 2^D.digits) (hw : total n σ < 2^w)
    (hQ : 4 ≤ Q) (hz : 64*Q*outerColors B Q ≤ total n σ) (hξ : 0 ≤ ξ)
    (hg : Bounded (4*total n σ) (q+1) ξ T A.G)
    (ha : A.Runs p Q (q+1) ξ T η) (hS : 2*total n σ/B ≤ S)
    (hβ : total n σ ≤ B*S) (hk : 2*k ≤ n) (hl : h+S ≤ k)
    (i : Fin (innerCount Q)) (j : ZMod (colorNode B 64 i.val)) :
    Clean (seeded (motor D Q q B w m g) (recordCode m g) (tagCode (D.Coords Q (q+1)) (innerCount Q))
      (fun _ => Equiv.refl (Fin n)))
      (SeedPaired (pairs (2*(n/2-k)) (show 2*(n/2-k)+2*k ≤ n by omega)))
      (A.plan D hB z hm hu hh hs hp p i j)
      (blockDiagonal (oneColor D Q (q+1) z i T A.G j)) η := by
  have hb : colorNode B 64 i.val ≤ outerColors B Q := peak_le (by omega) (by decide) i
  have hb' : B ≤ colorNode B 64 i.val := base_le (by omega) (by decide) i.val
  have h₁ := A.loan_clean D hb z i j hm hu hh hs hp (hb.trans_lt hd) hw (by omega)
    ((Nat.mul_le_mul_left _ hb).trans hz) hξ hg ha
    ((Nat.div_le_div_left hb' (NeZero.pos B)).trans hS) hβ hk hl
  have h₂ := h₁.onWires (growAt n (RecordWires m g) _
    (room D Q (q+1) (innerCount Q) w _ hb))
  rw [grow_seed] at h₂
  exact h₂

end Payload
end CoulombDynamics.Workspace.Borrow
