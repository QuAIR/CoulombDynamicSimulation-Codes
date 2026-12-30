module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.TransitCost
public import CoulombDynamics.Workspace.Routing.SortWalk

/-!
# Generating a partial scatter and its loading circuit

The two sort banks use the same switch generator. Routing back reuses
the same counter space and reads the comparison steps in reverse.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Partition

open Execution Workspace Workspace.Routing Workspace.Borrow CoulombDynamics.Uniform

set_option synthInstance.maxSize 2048

namespace Dock

variable {P W : Type} [Fintype P] [Address P] [Fintype W] [Address W]

def initWalk (z : Bits W) : Walk (Fintype.card W) 3 1 (init z) :=
  acrossWalk _ one (fun i => Parallel.literal (z i))
    (r:=1) (fun i => by simp [Parallel.literal]) le_rfl

def openWalk (e : P ↪ W) (z : Bits W) :
    Walk (Fintype.card W) 9 2 (openBank e z) :=
  ((initWalk z).embed Function.Embedding.inr).chain
    (((swapWalk P).mono (Fintype.card_le_of_embedding e) le_rfl le_rfl).embed
      (Function.Embedding.sumMap (Function.Embedding.refl P) e))

end Dock

namespace Exchange

def keyWalk (k w : ℕ) (I : Type) :
    Walk (2^(k+1)) (4*wide k w+2) 1 (keyCode k w I) :=
  acrossWalk _ positionPort (localCode w) (fun i => (local_length w i).le)
    (by simp [Index])

def bothRate (k w d : ℕ) := sortRate k (wide k w) d + sortRate k (wide k w) d + 1

def bothWalk (k w : ℕ) (I : Type) [Fintype I] [Address I] :
    Walk (2^(k+1)) (bothRate k w (Fintype.card I)) 3 (both k w I) :=
  let a := (sortWalk k (wide k w) I).mono
    (show 2^k ≤ 2^(k+1) by rw [pow_succ]; omega) le_rfl le_rfl
  (a.embed (Function.Embedding.inl.trans Function.Embedding.inr)).chain
    (a.embed (Function.Embedding.inr.trans Function.Embedding.inr))

def payloadWalk (k : ℕ) (I : Type) [Fintype I] [Address I] :
    Walk (2^(k+1)) ((Fintype.card I+1)*5) 1 (swapRows (Payload k I)) :=
  (swapWalk _).scale (by simp [Payload,Index,mul_comm])

def stageRate (k w d : ℕ) := 4*wide k w+2+(d+1)*5+1 + bothRate k w d+1

def stageWalk (k w : ℕ) (I : Type) [Fintype I] [Address I] (right : Bool) :
    Walk (2^(k+1)) (stageRate k w (Fintype.card I)) 4 (stage k w I right) :=
  ((keyWalk k w I).chain ((payloadWalk k I).embed (transfer right))).append
    (bothWalk k w I)

def applyRate (k w d : ℕ) := stageRate k w d + (d+1)*5+1 + stageRate k w d + 1

def applyWalk (k w : ℕ) (I : Type) [Fintype I] [Address I] :
    Walk (2^(k+1)) (applyRate k w (Fintype.card I)) 6 (apply k w I) :=
  ((stageWalk k w I false).append ((payloadWalk k I).embed bridge)).append
    (stageWalk k w I true).adjoint

end Exchange

namespace Transit

variable {S T : Type} {k : ℕ} [Fintype S] [Address S] [Fintype T] [Address T]
  (e : (S ⊕ T) ↪ Index (k+1)) (addr : T → ℕ)

def stageRate (k w d : ℕ) := (Exchange.space k w d+1)*9

def stageWalk (w : ℕ) (I : Type) [Fintype I] [Address I] :
    Walk (2^(k+1)) (stageRate k w (Fintype.card I)) 2 (stage e addr w I) :=
  (Dock.openWalk (slot e) (literal e addr w I)).scale
    ((Exchange.wires k w I).trans_eq (Nat.mul_comm _ _))

def deviceRate (k w d : ℕ) := stageRate k w d + Exchange.applyRate k w d+1 +
  stageRate k w d+1

def deviceWalk (w : ℕ) (I : Type) [Fintype I] [Address I] :
    Walk (2^(k+1)) (deviceRate k w (Fintype.card I)) 8 (device e addr w I) :=
  let a := stageWalk e addr w I
  (a.append ((Exchange.applyWalk k w I).embed Function.Embedding.inr)).append a.adjoint

end Transit
end CoulombDynamics.Partition
