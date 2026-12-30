module

public import CoulombDynamics.Workspace.Borrow.Batch

/-!
# A single prepared subgroup with untouched spectators
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1800000

variable {n S w m g Q P b K M B : ℕ} {σ R : Type} [Fintype σ] [NeZero b]
    (A : Payload n m g w σ) (D : Seed.BinaryField)
    (hb : b ≤ M) (z : Packed n σ → D.carrier) (i : Fin K) (j : ZMod b)

abbrev testCost (D : Seed.BinaryField) (Q P : ℕ) := pointCost D.digits (2*Q*P)

abbrev filterCost (D : Seed.BinaryField) (Q P K w M : ℕ) :=
  qualifiedCost D.digits (2*Q*P) K w M

theorem filter_pos (D : Seed.BinaryField) (Q P K w M : ℕ) :
    1 ≤ filterCost D Q P K w M := by
  unfold filterCost qualifiedCost
  omega

abbrev Deposit (S w m g : ℕ) (R : Type) (D : Seed.BinaryField) (Q P K M : ℕ) :=
  Loader.Store S w m g (filterCost D Q P K w M) (commandCost K w M) R

namespace Payload

variable [NeZero S] (Q P B : ℕ)

def layer (q : Program (Window.Array S w m g ⊕ R)) :=
  Loader.invoke A.order A.src (qualified D Q P w hb z i j)
    (commands (D.Coords Q P) Q (total n σ) hb i j) (filter_pos D Q P K w M) B q

theorem layer_length (q : Program (Window.Array S w m g ⊕ R)) :
    (A.layer D hb z i j Q P B q).length ≤
      2*Loader.cost S B (filterCost D Q P K w M) (commandCost K w M) w
        (Fintype.card (RecordWires m g)) + q.length :=
  Loader.invoke_length ..

variable {Q P B} {ξ T η : ℝ} [Fintype R] [DecidableEq R]

theorem layer_clean (hd : b < 2^D.digits) (hw : total n σ < 2^w) (hQ : 1 ≤ Q)
    (hz : 64*Q*b ≤ total n σ) (hξ : 0 ≤ ξ) (hg : Bounded (4*total n σ) P ξ T A.G)
    {q : Program (Window.Array S w m g ⊕ R)} (ha : A.Runs q Q P ξ T η)
    (hS : 2*total n σ/b ≤ S) (hu : S ≤ n/2) (hB : total n σ ≤ B*S)
    (hn : n/2 < 2^w) :
    let r := controls D b Q P K w z
    let s := qualified D Q P w hb z i j ∘ packedPairs n σ
    let e := (visible (FrontRows n S) (recordCode m g) r).trans (pad _ (Deposit S w m g R D Q P K M))
    ∃ F, (∀ u, Localizes (permFront hu (arrangement r (RecordWires m g) s hn u))
          (F u) (oneColor D Q P z i T A.G j u)) ∧
      ‖Program.eval (A.layer D hb z i j Q P B q) * encode e -
        encode e * blockDiagonal F‖ ≤ η := by
  let r := controls D b Q P K w z
  let s := qualified D Q P w hb z i j
  let a := catalog n A.order
  have hf (u) (t : Guide S w) : (commands (D.Coords Q P) Q (total n σ) hb i j t).bit (r u) =
      descriptors w t.1.val (capacity D b Q P z i u) (a.addresses s (r u)).length b t.2 := by
    rw [a.count]
    exact commands_bit D hb hd hw z i j u t
  exact Loader.clean A.order A.src s _ (filter_pos D Q P K w M) r b (capacity D b Q P z i)
    (fun u => A.fits D hb z i j u hd hw hz)
    (fun u => width D z i u hS) hB hw hu hf _
    (fun u => aligned_catalog A.order s _ (arrangement_stable r (RecordWires m g) _ hn u))
    ha.pos (fun u => A.solves D hb z i j u hd hw hQ hz hξ hg ha _ rfl _ _)

end Payload
end CoulombDynamics.Workspace.Borrow
