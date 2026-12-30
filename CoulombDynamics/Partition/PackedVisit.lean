module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.TransitVisit
public import CoulombDynamics.Partition.PackedLiteral

/-!
# Indexed constant bits in both physical transfer cursors

A loader receives the arithmetic row-bit function. The specification
using inverse images of the original embedding appears only in the
equality of the emitted lists.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Transit

open Execution Workspace Workspace.Routing CoulombDynamics.Uniform
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {S T I D : Type} {w k n a z : ℕ} [Fintype S] [Address S] [Fintype T] [Address T] [Fintype I] [Address I]
  [DecidableEq I] (e : (S ⊕ T) ↪ Index (k+1)) (f : T → ℕ)

def cursor (I : Type) [Fintype I] [Address I] [DecidableEq I] (w : ℕ)
    (u : Bits (Exchange.Wires k w I)) (hu : literal e f w I = u) :
    Walk (2^(k+1)) (deviceRate k w (Fintype.card I)) 8 (device e f w I) := by
  let t := (Dock.openWalk (slot e) u).scale
    ((Exchange.wires k w I).trans_eq (Nat.mul_comm _ _))
  let c := (t.append ((Exchange.applyWalk k w I).embed Function.Embedding.inr)).append t.adjoint
  exact c.cast (by rw [device,stage,hu])

def routedBits (I : Type) [Fintype I] [Address I] [DecidableEq I] (w : ℕ)
    (u : Bits (Exchange.Wires k w I)) (hu : literal e f w I = u)
    (hr : deviceRate k w (Fintype.card I) ≤ a) (hp : 2^(k+1) ≤ n*z) :
    Walk n ((z+1)*a) 8 (device e f w I) :=
  ((cursor e f I w u hu).mono le_rfl hr le_rfl).scale (hp.trans_eq (Nat.mul_comm ..))

def moveBits (j : Ports S T I w ↪ D)
    (u : Bits (Exchange.Wires k w I)) (hu : literal e f w I = u)
    (hr : deviceRate k w (Fintype.card I) ≤ a) (hp : 2^(k+1) ≤ n*z) (hn : 0 < n) :
    Visit ((z+1)*a+8) (n*(2*((z+1)*a))) (moveStage j e f).program :=
  Visit.fromWalk ((routedBits e f I w u hu hr hp).compile.onWires
    (Function.Embedding.sumMap j (Function.Embedding.refl _))) hn

theorem cursor_code (I : Type) [Fintype I] [Address I] [DecidableEq I] (w : ℕ)
    (u : Bits (Exchange.Wires k w I)) (hu : literal e f w I = u) :
    (cursor e f I w u hu).code = (deviceWalk e f w I).code := by
  subst u
  rfl

end CoulombDynamics.Partition.Transit
