module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.LeafPrice
public import CoulombDynamics.Partition.LeafIdle
public import CoulombDynamics.Partition.Procedure

/-!
# The clean, parallel small-group component of one level
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.LeafTransfer

open Execution ColorWord Workspace Workspace.Routing
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 300000

variable {n m g N S Q P H W w : ℕ} {J V σ M : Type} {ξ T ε : ℝ}
  [Fintype M] [Address M] [DecidableEq M] {q : Program (LeafBus Q w m g ⊕ M)}

def procedure (S : ℕ) (q : Program (LeafBus Q w m g ⊕ M)) :
    Procedure (Array S w m g) where
  Aux := Scratch (levels S Q) S Q w m g M
  program := solve (plan S Q) q

theorem fits (leaf : Overhead) (hQ : 4 ≤ Q) (hq : Q ≤ H) (hw : w ≤ H)
    (hs : S < 2^w) (hS : 0 < S) (hl : leafWidth Q < 2^w)
    (hm : m ≤ 2^H) (hg : g ≤ 2^H)
    (hmem : Fintype.card M = leaf H) (hlen : q.length ≤ leaf H) :
    (procedure S q).Fits (S * budget leaf H) (budget leaf H) := by
  have hr := rate_le leaf hQ hq hw hs hl hm hg
  have hv := Nat.mul_le_mul_left S hr
  have ha := space hS Q w m g M
  rw [hmem] at ha
  exact ⟨ha.trans hv,(length hS hlen).trans hv,
    Instances.runs ((depth S hlen).weaken hr)⟩

theorem procedure_idle (hs : S < 2^w) (hl : leafWidth Q < 2^w) (hq : Sends q 0 0) :
    (procedure S q).Idle :=
  Instances.sends (idle (plan S Q) (LeafKey.bound hs hl) hq)

theorem procedure_acts [Fintype J] (A : Layout N S J V) (D : System n m g N w σ V)
    (hS : S ≤ 2*N) (hw : 2*N < 2^w) (hl : leafWidth Q < 2^w)
    (h : A.Valid D Q P W ξ T) (hq : Ready D Q P ξ T ε q) (hε : 0 ≤ ε) :
    (procedure S q).Acts (A.embedding D) (A.smallTarget D Q T) (S * ε) :=
  Instances.error (error A D q (plan S Q) hS hw hl h hq hε)

end CoulombDynamics.Partition.Window.LeafTransfer