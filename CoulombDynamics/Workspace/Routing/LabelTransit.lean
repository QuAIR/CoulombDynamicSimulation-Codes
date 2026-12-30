module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.LabelSort
public import CoulombDynamics.Partition.PackedVisit

/-!
# Finite routing labels with explicit bits for the active transfer
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Partition

open Execution Workspace Workspace.Routing Workspace.Borrow CoulombDynamics.Uniform

set_option synthInstance.maxSize 4096

namespace Dock

variable {P W : Type} [Fintype P] [Address P] [Fintype W] [Address W]

def init_annotated (z : Bits W) : Annotated 1 (initWalk z).code :=
  across_annotated _ one (fun i => Parallel.literal (z i))
    (r:=1) (fun i => by simp [Parallel.literal]) le_rfl
    (fun i => load_labelled (S:=Empty) (fun _ : Unit => (Source.literal (z i) : Source Empty)))

def open_annotated (e : P ↪ W) (z : Bits W) : Annotated 1 (openWalk e z).code :=
  ((init_annotated z).embed Function.Embedding.inr).append
    ((swap_annotated P).embed (Function.Embedding.sumMap (Function.Embedding.refl P) e))

end Dock

namespace Exchange

def local_labelled {k : ℕ} (w : ℕ) (i : Index (k+1)) : Code.Labelled 1 (localCode w i) :=
  (load_labelled (S:=Empty) (mirror w i)).append (load_labelled (S:=Empty) (offset k w))

def key_annotated (k w : ℕ) (I : Type) : Annotated 1 (keyWalk k w I).code :=
  across_annotated _ positionPort (localCode w) (fun i => (local_length w i).le)
    (by simp [Index]) (local_labelled w)

def both_annotated (k w : ℕ) (I : Type) [Fintype I] [Address I] : Annotated 2 (bothWalk k w I).code :=
  let a := sort_annotated k (wide k w) I
  (a.embed (Function.Embedding.inl.trans Function.Embedding.inr)).append
    (a.embed (Function.Embedding.inr.trans Function.Embedding.inr))

def payload_annotated (k : ℕ) (I : Type) [Fintype I] [Address I] : Annotated 1 (payloadWalk k I).code :=
  swap_annotated (Payload k I)

def stage_annotated (k w : ℕ) (I : Type) [Fintype I] [Address I] (right : Bool) :
    Annotated 2 (stageWalk k w I right).code :=
  (((key_annotated k w I).append ((payload_annotated k I).embed (transfer right))).mono
    (by decide : 1 ≤ 2)).append (both_annotated k w I)

def apply_annotated (k w : ℕ) (I : Type) [Fintype I] [Address I] : Annotated 2 (applyWalk k w I).code :=
  ((stage_annotated k w I false).append
    (((payload_annotated k I).embed bridge).mono (by decide))).append
      (stage_annotated k w I true).adjoint

end Exchange

namespace Transit

variable {S T : Type} {k : ℕ} [Fintype S] [Address S] [Fintype T] [Address T]
  (e : (S ⊕ T) ↪ Index (k+1)) (f : T → ℕ)

def cursor_annotated (I : Type) [Fintype I] [Address I] [DecidableEq I] (w : ℕ)
    (u : Bits (Exchange.Wires k w I)) (hu : literal e f w I = u) :
    Annotated 2 (cursor e f I w u hu).code :=
  let t := (Dock.open_annotated (slot e) u).mono (by decide : 1 ≤ 2)
  (t.append ((Exchange.apply_annotated k w I).embed Function.Embedding.inr)).append t.adjoint

end Transit

end CoulombDynamics.Partition
