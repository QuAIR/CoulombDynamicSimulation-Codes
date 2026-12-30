module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.SortPrint
public import CoulombDynamics.Workspace.Routing.TransitWalk

/-!
# Pulse descriptions for stable scatter and its inverse

Only the comparison history controls a payload swap. Routing back
and uncomputing the two key arrays do not add controls.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution Workspace Workspace.Routing Workspace.Borrow

set_option synthInstance.maxSize 2048

namespace Dock

variable {P W : Type} [Fintype P] [Address P] [Fintype W] [Address W]

theorem init_printable (z : Bits W) : Code.Printable 1 (init z) :=
  across_printable one (fun i => Parallel.literal (z i))
    (fun i => load_printable (S := Empty) (fun _ : Unit => (Source.literal (z i) : Source Empty)))

theorem openBank_printable (e : P ↪ W) (z : Bits W) : Code.Printable 1 (openBank e z) :=
  ((init_printable z).onWires Function.Embedding.inr).append
    ((swapRows_printable P).onWires (Function.Embedding.sumMap (Function.Embedding.refl P) e))

end Dock

namespace Exchange

theorem local_printable {k : ℕ} (w : ℕ) (i : Index (k+1)) : Code.Printable 1 (localCode w i) :=
  (load_printable (S := Empty) (mirror w i)).append (load_printable (S := Empty) (offset k w))

theorem key_printable (k w : ℕ) (I : Type) : Code.Printable 1 (keyCode k w I) :=
  across_printable positionPort (localCode w) (local_printable w)

theorem both_printable (k w : ℕ) (I : Type) [Fintype I] [Address I] : Code.Printable 2 (both k w I) :=
  let a := sortCircuit_printable k (wide k w) I
  (a.onWires (Function.Embedding.inl.trans Function.Embedding.inr)).append
    (a.onWires (Function.Embedding.inr.trans Function.Embedding.inr))

theorem stage_printable (k w : ℕ) (I : Type) [Fintype I] [Address I] (right : Bool) :
    Code.Printable 2 (stage k w I right) :=
  (((key_printable k w I).append ((swapRows_printable (Payload k I)).onWires (transfer right))).mono
    (by decide : 1 ≤ 2)).append (both_printable k w I)

theorem apply_printable (k w : ℕ) (I : Type) [Fintype I] [Address I] : Code.Printable 2 (apply k w I) :=
  ((stage_printable k w I false).append
    (((swapRows_printable (Payload k I)).onWires bridge).mono (by decide : 1 ≤ 2))).append
      (stage_printable k w I true).inverse

end Exchange

namespace Transit

variable {S T : Type} {k : ℕ} [Fintype S] [Address S] [Fintype T] [Address T]
  (e : (S ⊕ T) ↪ Index (k+1)) (addr : T → ℕ)

theorem stage_printable (w : ℕ) (I : Type) [Fintype I] [Address I] : Code.Printable 1 (stage e addr w I) :=
  Dock.openBank_printable (slot e) (literal e addr w I)

theorem device_printable (w : ℕ) (I : Type) [Fintype I] [Address I] : Code.Printable 2 (device e addr w I) :=
  let a := (stage_printable e addr w I).mono (by decide : 1 ≤ 2)
  (a.append ((Exchange.apply_printable k w I).onWires Function.Embedding.inr)).append a.inverse

end Transit

end CoulombDynamics.Partition
