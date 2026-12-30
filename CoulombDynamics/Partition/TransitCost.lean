module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.TransitDevice

/-!
# Cost of the entire transfer, including loading, pads and erasure
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Transit

open Execution Workspace Workspace.Routing Workspace.Borrow
set_option synthInstance.maxSize 2048

def cost (k w d : ℕ) := 8 * (Exchange.space k w d + 1) + Exchange.cost k w d

variable {S T I : Type} {k w : ℕ} [Fintype S] [Address S] [Fintype T] [Address T] [Fintype I] [Address I]
  (e : (S ⊕ T) ↪ Index (k+1)) (addr : T → ℕ)

theorem stage_length (w : ℕ) (I : Type) [Fintype I] [Address I] :
    (stage e addr w I).length ≤ 4 * Fintype.card (Exchange.Wires k w I) := by
  refine (Dock.length _ _).trans ?_
  have h := Fintype.card_le_of_embedding (slot (w := w) (I := I) e)
  omega

theorem length (w : ℕ) (I : Type) [Fintype I] [Address I] :
    (device e addr w I).length ≤ 2^(k+1) * cost k w (Fintype.card I) := by
  simp only [device,List.length_append,Code.length_inverse,Code.length_onWires]
  rw [cost,Nat.mul_add,Nat.mul_left_comm _ 8, Nat.mul_add]
  have hw := Exchange.wires k w I
  have hl := Exchange.length k w I
  have hs := stage_length e addr w I
  omega

theorem depth [DecidableEq S] [DecidableEq T] (w : ℕ) (I : Type) [Fintype I] [Address I] [DecidableEq I] :
    RunsIn (Code.compile (device e addr w I)) (cost k w (Fintype.card I)) := by
  have h : RunsIn (Code.compile (stage e addr w I)) 4 := Dock.depth _ _
  simp only [device,Code.compile_append,Code.compile_onWires]
  exact ((h.serial ((Exchange.depth ..).map _)).serial (reverse_depth h)).weaken
    (by unfold cost; omega)

theorem scratch (k w : ℕ) (I : Type) [Fintype I] [Address I] :
    Fintype.card (Exchange.Wires k w I) ≤ 2^(k+1) * cost k w (Fintype.card I) :=
  (Exchange.wires k w I).trans (Nat.mul_le_mul_left _ (by unfold cost; omega))

def packing (S T : Type) [Fintype S] [Address S] [Fintype T] [Address T] {k : ℕ}
    (h : Fintype.card S + Fintype.card T ≤ 2^(k+1)) : (S ⊕ T) ↪ Index (k+1) :=
  (Address.number (S ⊕ T)).toEmbedding.trans (Fin.castLEEmb (by simpa using h))

end CoulombDynamics.Partition.Transit