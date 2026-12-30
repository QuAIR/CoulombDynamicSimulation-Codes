module

public import CoulombDynamics.Partition.LeafView
public import CoulombDynamics.Partition.LeafCall

/-!
# One solver per potential leaf and end-to-end cleanup

The cost of a leaf solver is paid at each potential starting row.
The error at a level is at most the number of rows times its individual
error bound. An empty arrangement has exactly zero error.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.LeafTransfer

open Execution ColorWord Workspace Workspace.Routing Workspace.Borrow
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 220000

variable {n m g N S Q P W w k : ℕ} {J V σ M : Type} {ξ T ε : ℝ}

def applyAt (k S : ℕ) (q : Program (LeafBus Q w m g ⊕ M)) (i : Fin S) :
    Program (Wires k S Q w m g M) := Program.onWires (localBank i) q

def solve (e : Plan k S Q) (q : Program (LeafBus Q w m g ⊕ M)) : Program (Wires k S Q w m g M) :=
  let t := Code.compile (transfer e w m g M)
  t ++ Bank.array (applyAt k S q) ++ Program.inverse t

variable [Fintype M] [DecidableEq M] [Fintype J]
  (A : Layout N S J V) (D : System n m g N w σ V)
  (q : Program (LeafBus Q w m g ⊕ M)) (e : Plan k S Q)
  (d : A.States D ↪ Bits (Wires k S Q w m g M))

theorem call_head (h : A.Valid D Q P W ξ T) (hq : Ready D Q P ξ T ε q) (hε : 0 ≤ ε)
    (hd : ∀ x, d x = staged A D k Q M x) (j : J) :
    ‖Program.eval (applyAt k S q (A.heads j)) * encode d -
      encode d * Subsystem.inflate (Equiv.piSplitAt j (fun i => D.Data (A.span i)))
        (A.smallPart D Q T j)‖ ≤ ε := by
  refine A.head_error D q d j (localBank (A.heads j)) h hq hε ?_ ?_ ?_
  · intro hi x
    rw [hd]
    refine off A D k Q M x _ ?_
    intro i he
    exact i.property ((A.cells.head_injective he).symm ▸ hi)
  · intro hi x
    rw [hd]
    exact view_leaf A D k Q M x ⟨j,hi⟩
  · intro hi x y hxy
    rw [hd,hd]
    exact spectator A D k M ⟨j,hi⟩ x y hxy

theorem calls_error (h : A.Valid D Q P W ξ T) (hq : Ready D Q P ξ T ε q) (hε : 0 ≤ ε)
    (hd : ∀ x, d x = staged A D k Q M x) :
    ‖Program.eval (Bank.array (applyAt k S q)) * encode d - encode d * A.smallTarget D Q T‖ ≤
      S * ε := by
  have he := Bank.array_error A.heads (A.smallPart D Q T) (MonoidHom.id _)
    (applyAt k S q) d ε (A.small_unitary D Q T) (fun _ hx => hx) hε
    (call_head A D q d h hq hε hd)
  rw [Fintype.card_fin] at he
  apply he
  intro i hi x
  have hv : d x ∘ localBank i = 0 := by
    rw [hd]
    exact off A D k Q M x i (fun j h => hi ⟨j.val,h⟩)
  exact Sends.onWires _ (by rw [hv]; exact Instances.sends hq.idle) rfl

theorem error (hS : S ≤ 2*N) (hw : 2*N < 2^w) (hl : leafWidth Q < 2^w)
    (h : A.Valid D Q P W ξ T) (hq : Ready D Q P ξ T ε q) (hε : 0 ≤ ε) :
    let d := (A.embedding D).trans (pad _ (Scratch k S Q w m g M))
    ‖Program.eval (solve e q) * encode d - encode d * A.smallTarget D Q T‖ ≤ S * ε := by
  let d := (A.embedding D).trans (pad _ (Scratch k S Q w m g M))
  have hs (x : A.States D) :
      Sends (Code.compile (transfer e w m g M)) (d x) (staged A D k Q M x) :=
    sends e A D hS hw hl x
  let b := CleanMap.image d hs
  exact CleanMap.staged (d := b) hs (calls_error A D q b h hq hε (fun _ => rfl))

end CoulombDynamics.Partition.Window.LeafTransfer
