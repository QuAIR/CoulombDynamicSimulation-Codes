module

public import CoulombDynamics.Uniform.Stream.Walk
public import CoulombDynamics.Partition.Compiler

/-!
# Streaming the forward, inverse and final calls

Only the four external fragments are charged as local code. The full
inner streams retain their own loop structure through all three calls.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Walk

open Execution CoulombDynamics.Partition

variable {n r d r' d' c : ℕ} {W : Type} [DecidableEq W]

def recoverRate (c r s : ℕ) := c+2*r+s+10

def recover (S : Surround W) (hS : S.localGates ≤ c) {F J : Timed W}
    (x : Walk n r d F.gates) (y : Walk n r' d' J.gates) :
    Walk n (recoverRate c r r') (max d d'+6) (S.fill F J).gates :=
  let a := leaf n (le_refl S.enter.gates.length)
  let b := leaf n (le_refl S.toInverse.gates.length)
  let e := leaf n (le_refl S.toLast.gates.length)
  let f := leaf n (le_refl S.leave.gates.length)
  (a.append (x.append (b.append (y.inverse.append (e.append (x.append f)))))).mono
    le_rfl (by unfold Surround.localGates at hS; unfold recoverRate; omega) (by omega)

end CoulombDynamics.Uniform.Walk
