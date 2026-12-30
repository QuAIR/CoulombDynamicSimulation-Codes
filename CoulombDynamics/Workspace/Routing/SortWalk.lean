module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.PrefixWalk
public import CoulombDynamics.Workspace.Routing.GateCursor

/-!
# Nested switch and layer counters for bitonic sorting

The address of each operand is computed by the compiled endpoint
controller. No list of comparison layers is stored.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing

open Execution CoulombDynamics.Uniform

set_option synthInstance.maxSize 2048

variable {k : ℕ} (w : ℕ) (I : Type) [Fintype I] [Address I]

def sortRate (k w d : ℕ) := (k+1)^2 * (switchCost w d+2)+1

def layerCode (j : Fin (sort k true).length) : Code (SortWires k w I) :=
  across (GateCursor.bus j) (fun _ => switching w I)

theorem layerCode_eq (j : Fin (sort k true).length) :
    layerCode w I j = Code.onWires (historyAt j) (stage w I ((sort k true).get j)) := by
  unfold layerCode stage across sweep sequential
  rw [Code.onWires,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  have he : GateCursor.bus (w:=w) (I:=I) j i =
      (atPair ((sort k true).get j) i).trans (historyAt j) :=
    Function.Embedding.ext fun a => (GateCursor.wire_eq j i a).trans (address_eq j i a)
  rw [← Code.onWires,remap_twice,he]

theorem layerLoop (k : ℕ) :
    (List.finRange (sort k true).length).flatMap (layerCode w I) = sortCircuit k w I := by
  rw [sortCircuit,unroll]
  exact List.flatMap_congr fun j _ => layerCode_eq w I j

def layerWalk (j : Fin (sort k true).length) :
    Walk (2^k) (switchCost w (Fintype.card I)+2) 1 (layerCode w I j) :=
  acrossWalk _ (GateCursor.bus j) (fun _ => switching w I)
    (fun _ => switching_length w I) (by simp [Index])

def sortWalk (k w : ℕ) (I : Type) [Fintype I] [Address I] :
    Walk (2^k) (sortRate k w (Fintype.card I)) 2 (sortCircuit k w I) :=
  ((Walk.loop (layerWalk (k:=k) w I)).cast (layerLoop w I k)).mono
    le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right _ (layer_bound k)) _) le_rfl

end CoulombDynamics.Workspace.Routing
