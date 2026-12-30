module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Allocate
public import CoulombDynamics.Partition.TransitCost

/-!
# Partial exchanges on arbitrary selected ports
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Transit

open Execution Workspace Workspace.Routing Workspace.Borrow
open scoped Classical
set_option synthInstance.maxSize 2048

variable {S T I D : Type} {w k : ℕ} [Fintype S] [Address S] [Fintype T] [Address T] [Fintype I] [Address I] [DecidableEq I]
  (f : Ports S T I w ↪ D) (e : (S ⊕ T) ↪ Index (k+1)) (a : T → ℕ)

def moveStage : Procedure D where
  Aux := Exchange.Wires k w I
  program := Program.onWires (Function.Embedding.sumMap f (Function.Embedding.refl _))
    (Code.compile (device e a w I))

variable [DecidableEq S] [DecidableEq T] [DecidableEq D]

theorem moveStage_fits : (moveStage f e a).Fits (2^(k+1) * cost k w (Fintype.card I))
    (cost k w (Fintype.card I)) := by
  refine ⟨scratch _ _ _,?_,(depth e a w I).map _⟩
  simp only [moveStage,Program.length_onWires,Code.length_compile]
  exact length e a w I

variable [Fintype D] (ha : Function.Injective a) (hw : ∀ t, a t + 1 < 2^w)
include ha hw

theorem moveStage_moves (x : S → ℕ) (p u : S → Bits I) (q v : T → Bits I)
    (h : Match a x p u q v) (y z : Bits D)
    (hy : y ∘ f = ports w x p q) (hz : z ∘ f = ports w x u v)
    (ho : ∀ i, i ∉ Set.range f → z i = y i) :
    Sends (moveStage f e a).program (pad D _ y) (pad D _ z) := by
  unfold moveStage
  dsimp only
  apply Sends.onWires
  · have he := moves e a x p q ha hw h
    unfold Moves at he
    convert he using 1
    · funext i
      rcases i with i|i
      · exact congrFun hy i
      rfl
    funext i
    rcases i with i|i
    · exact congrFun hz i
    rfl
  rw [rest_eq_iff]
  rintro (i|i) hi
  · apply ho
    rintro ⟨j,rfl⟩
    exact hi ⟨.inl j,rfl⟩
  rfl

theorem moveStage_idle : (moveStage f e a).Idle := by
  have hh : Match a (0 : S → ℕ) (0 : S → Bits I) 0 0 0 :=
    ⟨fun _ => .inl ⟨rfl,rfl⟩,fun _ _ _ h => (h rfl).elim,fun _ _ => rfl⟩
  have hx : (0 : Bits D) ∘ f = ports w 0 0 0 := by
    funext i
    rcases i with ⟨i,b⟩|i|i
    · change 0 = digits w 0 b
      rw [digits_zero]
      rfl
    · rfl
    rfl
  have h := moveStage_moves f e a ha hw 0 0 0 0 0 hh 0 0 hx hx (fun _ _ => rfl)
  have he : pad D (moveStage f e a).Aux 0 = 0 := by funext i; cases i <;> rfl
  rwa [he] at h

end CoulombDynamics.Partition.Transit
