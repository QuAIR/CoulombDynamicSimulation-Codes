module

public import CoulombDynamics.Partition.Dyes

/-!
# Segmented bucket ranks and broadcast of final bucket populations
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Workspace Workspace.Network Workspace.Routing Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

abbrev Counts (Q w : ℕ) := Hue Q × Fin w

variable [NeZero S]

def running (w : ℕ) (hn : S ≤ 2^k) :=
  (segmented (Network.add w) Segment.add_assoc hn).thenNet (interior (Fin w))

def ranks (N Q P w : ℕ) (hn : S ≤ 2^k) :=
  (rows (Fin S) (ballots N Q P w)).thenNet (columns (maxColors Q) (running w hn))

def tails (N Q P w : ℕ) (hn : S ≤ 2^k) :=
  zip (rows (Fin S) ((headerPort N Q P w).thenNet (Read.last w))) (ranks N Q P w hn)

def census (N Q P w : ℕ) (hn : S ≤ 2^k) :=
  (tails N Q P w hn).thenNet (backward (Counts Q w) hn)

variable (hn : S ≤ 2^k) (A : Layout N S J V) (D : System n m g N w σ V) (z : A.Names Q P)
  {x : Bits (Block S (Input N Q P w))} (hx : Labeled A D z x) (h : Widths N Q w) (j : J)

theorem ranks_run (x : Bits (Block S (Input N Q P w))) (i : Fin S) (t : Hue Q) :
    get (get ((ranks N Q P w hn).run x) i) t =
      Segment.field (inclusive (joint (Segment.operation (Network.add w)))
        (fun r => (vote N Q P w t).run (get x r)) i) := by
  let a := (rows (Fin S) (ballots N Q P w)).run x
  have he : (fun d : Fin S × Segment.Marked (Fin w) => a (d.1,t,d.2)) =
      Function.uncurry (fun r => (vote N Q P w t).run (get x r)) := by
    funext d
    exact Partition.Row.run_collect _ (get x d.1) t d.2
  change get ((running w hn).run (fun d => a (d.1,t,d.2))) i = _
  rw [he]
  rfl

include hx h in
theorem tails_mark (q : Fin (A.len j)) :
    Segment.mark (get ((tails N Q P w hn).run x) (A.cells.atRow j q)) = 1 ↔
      q.val+1 = A.len j := by
  change (Read.last w).run ((headerPort N Q P w).run (get x (A.cells.atRow j q))) () = 1 ↔ _
  rw [hx.row]
  exact (A.readout D h.capacity j q).last

include hx h in
theorem census_row (q : Fin (A.len j)) :
    get ((census N Q P w hn).run x) (A.cells.atRow j q) =
      get ((ranks N Q P w hn).run x) (A.cells.last j) := by
  have hb := A.cells.between (A.cells.row_inside j q)
  rw [census,run_thenNet,backward_at hn _ hb.2]
  · rw [tails,get_zip]
    rfl
  · right
    unfold Blocks.last
    rw [tails_mark hn A D z hx h]
    exact Nat.sub_add_cancel (A.cells.positive j)
  intro i hi ht
  obtain ⟨u,rfl⟩ := A.cells.row_exists (A.cells.inside_of_between (hb.1.trans hi) ht.le)
  rw [ne_eq,tails_mark hn A D z hx h]
  change A.cells.start j + u.val < (A.cells.last j).val at ht
  have htail : (A.cells.last j).val+1 = A.cells.start j + A.len j := A.cells.last_succ j
  omega

variable [NeZero Q] (hj : (A.span j).internal N Q) (hg : genuine (A.atGroup z j))

include hx h hj hg in
theorem ranks_sum (q : Fin (A.len j)) (c : ZMod (fan (A.atGroup z j))) :
    get (get ((ranks N Q P w hn).run x) (A.cells.atRow j q)) (hueAt h.four _ hg c) =
      digits w (∑ u ∈ Finset.range (q.val+1), Bucket.bit (A.colors z D j) c u) := by
  rw [ranks_run]
  apply Segment.count (a := A.cells.start j) (t := q.val) _ _ _ _ _ _
  · right
    let r : Fin (A.len j) := ⟨0,A.cells.positive j⟩
    have he : A.cells.head j = A.cells.atRow j r := Fin.ext (Nat.add_zero _).symm
    change Segment.mark ((vote N Q P w _).run (get x (A.cells.head j))) = 1
    rw [he,hx.row,vote_head A D z h]
  · intro i hi hs
    let r : Fin (A.len j) := ⟨i+1,by omega⟩
    have he : (⟨A.cells.start j+i+1,hs⟩ : Fin S) = A.cells.atRow j r :=
      Fin.ext (Nat.add_assoc ..)
    rw [he,hx.row,ne_eq,vote_head A D z h]
    exact Nat.succ_ne_zero _
  intro i hi hs
  let r : Fin (A.len j) := ⟨i,by omega⟩
  change Segment.field ((vote N Q P w _).run (get x (A.cells.atRow j r))) = _
  rw [hx.row]
  exact vote_count A D z h j hj hg r c

include hx h hj hg in
theorem ranks_used (q : Fin (A.len j)) (hu : q.val < (A.span j).count) :
    let c := A.colors z D j ⟨q.val,hu⟩
    get (get ((ranks N Q P w hn).run x) (A.cells.atRow j q)) (hueAt h.four _ hg c) =
      digits w (Bucket.preceding (A.colors z D j) c ⟨q.val,hu⟩ + 1) := by
  dsimp only
  rw [ranks_sum hn A D z hx h j hj hg]
  exact congrArg (digits w) (Bucket.bit_rank _ _ ⟨q.val,hu⟩ rfl)

include hx h hj hg in
theorem census_count (q : Fin (A.len j)) (c : ZMod (fan (A.atGroup z j))) :
    get (get ((census N Q P w hn).run x) (A.cells.atRow j q)) (hueAt h.four _ hg c) =
      digits w (Load.count (A.colors z D j) c) := by
  rw [census_row hn A D z hx h j q,Blocks.last,ranks_sum hn A D z hx h j hj hg,
    Bucket.bit_total]
  exact (A.fits j).trans_eq (Nat.sub_add_cancel (A.cells.positive j)).symm

end CoulombDynamics.Partition.Window.Dispatch
