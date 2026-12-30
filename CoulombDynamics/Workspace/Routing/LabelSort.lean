module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.LabelPrefix
public import CoulombDynamics.Partition.SortPrint

/-!
# Finite labels for bitonic layers and switches
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing

open Execution Borrow CoulombDynamics.Uniform

set_option synthInstance.maxSize 4096

def switching_labelled (w : ℕ) (I : Type) [Fintype I] [Address I] :
    Code.Labelled 2 (switching w I) :=
  (((Network.ge w).xorOut_labelled.onWires pairKeys).mono (by decide : 1 ≤ 2)).append
    (atBit_labelled (gateBit w) 1 (swapRows_labelled (Cell w I)))

def layer_annotated {k : ℕ} (w : ℕ) (I : Type) [Fintype I] [Address I] (j : Fin (sort k true).length) :
    Annotated 2 (layerWalk w I j).code :=
  across_annotated _ (GateCursor.bus j) (fun _ => switching w I)
    (fun _ => switching_length w I) (by simp [Index]) (fun _ => switching_labelled w I)

def sort_annotated (k w : ℕ) (I : Type) [Fintype I] [Address I] : Annotated 2 (sortWalk k w I).code :=
  let atLayer := Fin.cast (sort_count k true).symm
  let f := fun j : Fin (sort k true).length => (layerWalk w I j).code
  let x := Annotated.loop (f:=fun i : Fin (layerCount k) => f (atLayer i))
    (fun i => layer_annotated w I (atLayer i))
  x.cast (Stream.loop_ext (g:=f) (sort_count k true).symm fun _ _ h => congrArg f (Fin.ext h))

end CoulombDynamics.Workspace.Routing
