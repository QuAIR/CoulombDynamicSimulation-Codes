module

public import CoulombDynamics.Partition.LeafAction
public import CoulombDynamics.Partition.Instances

/-!
# Local error estimate for an arbitrary leaf placement
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Layout

open Execution ColorWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 280000

variable {n m g N S Q P W w : ℕ} {J V σ M U : Type} {ξ T ε : ℝ}
  [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype J]
  (A : Layout N S J V) (D : System n m g N w σ V)
  (q : Program (LeafBus Q w m g ⊕ M)) (d : A.States D ↪ Bits U)
  (j : J) (f : (LeafBus Q w m g ⊕ M) ↪ U)

theorem head_error [DecidableEq (LeafBus Q w m g ⊕ M)]
    (h : A.Valid D Q P W ξ T) (hq : Ready D Q P ξ T ε q) (hε : 0 ≤ ε)
    (hoff : (A.span j).internal N Q → ∀ x, d x ∘ f = 0)
    (hv : ∀ h : ¬(A.span j).internal N Q, ∀ x, d x ∘ f =
      D.leafInput (A.span j) M (A.fits j) h (x j))
    (hs : ¬(A.span j).internal N Q → ∀ x y : A.States D, (∀ i, i ≠ j → x i = y i) →
      rest f (d x) = rest f (d y)) :
    ‖Program.eval (Program.onWires f q) * encode d -
      encode d * Subsystem.inflate (Equiv.piSplitAt j (fun i => D.Data (A.span i)))
        (A.smallPart D Q T j)‖ ≤ ε := by
  by_cases hi : (A.span j).internal N Q
  · rw [smallPart,ite_eq_left hi,Subsystem.inflate_one]
    exact (CleanMap.idle f d 0 (hoff hi) (p := q) (Instances.sends hq.idle)).le.trans hε
  rw [smallPart,ite_eq_right hi]
  exact (CleanMap.place_error f d (D.leafInput (A.span j) M (A.fits j) hi)
    (Equiv.piSplitAt j (fun i => D.Data (A.span i))) (hv hi)
    (fun x y hxy => hs hi x y (fun i h => congrFun hxy ⟨i,h⟩)) q
    (D.target (A.span j) T)).trans (Instances.error (hq.solve _ (h.proper j) hi))

end CoulombDynamics.Partition.Window.Layout