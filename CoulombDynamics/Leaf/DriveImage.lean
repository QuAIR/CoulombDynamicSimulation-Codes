module

public import CoulombDynamics.Leaf.TimerImage
public import CoulombDynamics.Leaf.ScriptPacket
public import CoulombDynamics.Leaf.Drive

/-!
# A numerical replay of the complete path evaluator

Capturing the four expression tables is separate from replaying the
circuit. The table contains only tagged integer instructions and proofs
of size. The replay is equal to the original raw circuit as a value.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Timer

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Leaf.Formula CoulombDynamics.Leaf.Expr

structure Snapshot (D : Type) [Fintype D] (q a b t u s : ℕ) where
  first : Preparation D q a t
  second : Script.Packet (Pins D q) (Register q) D b b s u

namespace Snapshot

variable {X : Type*} {D : Type} {q J a b j k w : ℕ} {x : X → Bits D}
  {P : X → Pattern (Position q) J q}

variable {m t u s : ℕ} {U : X → Walk m (Position q)}
  {v : X → Position q → Lattice} {r : X → Reel m} {Y : X → Bits D} {ticket : X → ℕ}

variable [Fintype D] [Address D] [DecidableEq D]

def replay (e : Snapshot D q a b t u s) (k : ℕ) :
    RawScheme D (width q k a b t u s) :=
  e.second.replay (e.first.replay _) (Nat.succ_pos _)

variable (h : ∀ i : Fin q, Walk.Readable (state x P i.val) a P)
    (hq : q ≤ 2^k) (hm : Walk.limit m q ≤ 2^k)
    (hp : Walk.Builds (state x P q) 0 b U)
    (hv : ∀ i, Walk.Legal m (v i))
    (hr : ∀ j, Integer (state x P q) t (fun i => Walk.store (v i) (r i) 0 j))
    (hy : ∀ z : X → Memo q, Bus (finalState x P U v r z) u Y)
    (ht : ∀ z : X → Memo q, NatField (finalState x P U v r z) u ticket)
    (s : ℕ)

def capture : Snapshot D q a b t u s :=
  let z : X → Memo q := fun i j =>
    hp.val.foldl (Update.next (state x P q i)) (Walk.store (v i) (r i) 0) (.inr (.inr j))
  ⟨Preparation.capture h hr,
    Script.Packet.pack (ht z).val.term (fun i => (hy z i).val) s hp.property.1
      (ht z).property.1 (fun i => (hy z i).property.1)⟩

set_option maxHeartbeats 600000 in
theorem replay_capture :
    replay (capture h hp hr hy ht s) k = (drive h hq hm hp hv hr hy ht s).val := by
  unfold capture replay
  dsimp only
  erw [Script.Packet.replay_pack]
  have h₁ : (k+1)*updateCost q a < width q k a b t u s := by unfold width; omega
  have h₂ : (k+1)*(t+1) < width q k a b t u s := by unfold width; omega
  erw [Preparation.replay_capture h hr hq h₁ h₂]
  rfl

include hq hm hv in
theorem verified :
    let A := replay (capture h hp hr hy ht s) k
    (∀ mask, (A.protect.check s mask).budget ≤ budget (Fintype.card D) q k a b t u s) ∧
    ∀ i, A.Displays s (ticket i) (x i) (Y i) (U i (v i) (r i)).polar := by
  rw [replay_capture h hq hm hp hv hr hy ht s]
  exact (drive h hq hm hp hv hr hy ht s).property

end Snapshot
end CoulombDynamics.Leaf.Timer
