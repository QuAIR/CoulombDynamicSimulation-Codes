module

public import CoulombDynamics.Partition.NodeVisit
public import CoulombDynamics.Partition.TreeSources
public import CoulombDynamics.Partition.LeafVisit
public import CoulombDynamics.Partition.Budget

/-!
# A fixed physical compiler for a bank of recursively packed intervals
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord Schedule Dispatch.Costs CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

variable {n N Q P S w H m g d warm W : ℕ} {leaf : Overhead} {J σ V : Type}

/-- All constants are independent of the layout, seeds, and input data. -/
structure Driver (leaf : Overhead) (N Q P H m g w : ℕ) where
  room : Room N Q P w H
  modes : m ≤ 2^H
  grid : g ≤ 2^H
  positive : 1 ≤ P
  table : Program (LeafBus Q w m g ⊕ Fin (leaf H))
  length : table.length ≤ leaf H
  silent : Sends table 0 0

namespace Driver

variable (C : Driver leaf N Q P H m g w)

theorem small (C : Driver leaf N Q P H m g w) (hs : S ≤ 2*N) : S < 2^w :=
  hs.trans_lt C.room.capacity

theorem nextF_pos (hQ : 0 < Q) (warm : ℕ) (hS : 0 < S) : 0 < nextF Q warm S := by
  rw [nextF]
  split
  · have h := (reserved_bounds S hQ).2.2.1
    exact Nat.pos_of_mul_pos_left (hS.trans_le h)
  exact hS

theorem nextI_pos (hQ : 0 < Q) (warm : ℕ) (hS : 0 < S) : 0 < nextI Q warm S := by
  rw [nextI]
  split
  · have h := (reserved_bounds S hQ).2.2.2
    exact Nat.pos_of_mul_pos_left (hS.trans_le h)
  exact hS

theorem order_pos (C : Driver leaf N Q P H m g w) : 0 < Q := by
  have := C.room.four
  omega

def pair (C : Driver leaf N Q P H m g w) (warm S : ℕ) (hS : 0 < S) (hs : S ≤ 2*N)
    (f : Procedure (Array (nextF Q warm S) w m g))
    (i : Procedure (Array (nextI Q warm S) w m g)) : Procedure (Array S w m g) :=
  letI : NeZero S := ⟨hS.ne'⟩
  let hw := (C.small hs).le
  let p := Dispatch.call N Q P hw f
  let q := Dispatch.call N Q P hw i
  (LeafTransfer.procedure S C.table).serial (nodeStage C.room.four p q)

/-- Execution is controlled only by sizes. A terminal schedule has no occupied
interval and hence acts as the empty program on the live data. -/
def build (C : Driver leaf N Q P H m g w) :
    (d warm S : ℕ) → 0 < S → S ≤ 2*N → Procedure (Array S w m g)
  | 0, _, _, _, _ => Procedure.nil _
  | d+1, warm, S, hS, hs =>
    if warm = 0 ∧ S < Q^3 then Procedure.nil _
    else C.pair warm S hS hs
      (C.build d (warm-1) (nextF Q warm S) (nextF_pos C.order_pos warm hS)
        ((nextF_le Q warm S).trans hs))
      (C.build d (warm-1) (nextI Q warm S) (nextI_pos C.order_pos warm hS)
        ((nextI_le Q warm S).trans hs))

def physical (leaf : Overhead) := LeafTransfer.budget leaf + nodePrice + 3*Dispatch.work

def streaming (leaf : Overhead) :=
  LeafTransfer.traceCost leaf + tracePrice + 3*Dispatch.traceCost + 1

def rate (leaf : Overhead) := physical leaf + streaming leaf

/-- All control-tree forms use one common polynomial rate. -/
structure Bounds (C : Driver leaf N Q P H m g w) (S d : ℕ) (A : Schedule)
    (p : Procedure (Array S w m g)) where
  fits : p.Fits (A.volume * rate leaf H) (A.visits * rate leaf H)
  idle : p.Idle
  source : Program.Sourced C.table → p.Sourced
  trace : Visit ((d+1) * rate leaf H) (A.volume * rate leaf H) p.program

end Driver

end CoulombDynamics.Partition.Window
