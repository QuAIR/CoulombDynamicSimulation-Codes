module

public import CoulombDynamics.Partition.Chart
public import CoulombDynamics.Partition.Extended

/-!
# Error at one internal vertex on the joint logical register
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Layout

open Execution ColorWord Matrix Finset Schedule
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 540000

variable {n m g N S Q P w W d warm : ℕ} {J V σ : Type} (A : Layout N S J V)
  (D : System n m g N w σ V) [Fintype J] {ξ T : ℝ}

def batch (Q P : ℕ) [NeZero Q] (T : ℝ) : Batch (A.States D) (A.Joint D Q P) :=
  (Item.assemble (amplitude Q) (A.items D Q P T)).extend
    (A.jointChart D Q P T) (A.dataChart D Q P T)

theorem batch_load [NeZero Q] (T : ℝ) (x : A.States D) (z : A.Names Q P) :
    (A.batch D Q P T).load (x,z) = ∑ j, A.bill z j := A.load_eq D T x z

variable [NeZero Q] {A D}

omit [NeZero Q] in
theorem Valid.group (ha : A.Valid D Q P W ξ T) (hQ : 4 ≤ Q)
    (c : GroupSpec N) (hc : c ∈ A.groups D Q) :
    c.Valid Q P ξ T ∧ c.internal Q ∧ c.width ≤ W := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  exact ⟨(ha.proper _).group hQ j.property,j.property,ha.size _⟩

theorem Valid.item_bounds (ha : A.Valid D Q P W ξ T) (hQ : 4 ≤ Q) (hP : 1 ≤ P)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hT : 0 ≤ T) (ht : T ≤ step Q) :
    let gs := A.items D Q P T
    Batch.Bounds (Item.assemble (amplitude Q) gs) (amplitude Q)
      (nodeAllowance Q (maxColors Q)) W (gs.map Item.width).sum (gs.map Item.localError).sum := by
  obtain ⟨h,h'⟩ := amplitude_bounds (NeZero.pos Q)
  refine Item.assembled_bounds _ _ _ _ h h'.le ?_
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact (A.localGroup D Q j).item_valid ((ha.proper _).group hQ j.property)
    j.property hP hQ hξ hξ' hT ht (ha.size _)

theorem Valid.joint_error (ha : A.Valid D Q P W ξ T)
    (h : Geometry Q N d warm S W) (hs : ¬(warm = 0 ∧ S < Q ^ 3))
    (hQ : 128 ≤ Q) (hN : 0 < N) (hP : 1 ≤ P)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hT : 0 ≤ T) (ht : T ≤ step Q) :
    let B := A.batch D Q P T
    B.Coherent ∧ ‖B.execute (nextF Q warm S) (nextI Q warm S) - B.target‖ ≤
      10 * N * Real.exp (-(Q : ℝ) / 4) := by
  have h4 : 4 ≤ Q := by omega
  have hb := ha.item_bounds h4 hP hξ hξ' hT ht
  refine ⟨Batch.extend_coherent _ _ _ hb,?_⟩
  have he := Batch.execute_error Q warm S _ (A.jointChart D Q P T) (A.dataChart D Q P T)
    (A.load_le D Q P T) hb.preserves
  refine he.trans ?_
  have hn := node_batch_error (A.groups D Q) h hs hQ hN hP hξ hξ' hT ht
    (A.group_sizes D Q) (ha.group h4) (A.Rest D Q)
  dsimp only at hn
  rw [groups,List.map_map] at hn
  exact hn

end CoulombDynamics.Partition.Window.Layout
