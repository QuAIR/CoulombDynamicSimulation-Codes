module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.PrintRouting
public import CoulombDynamics.Workspace.Borrow.Loader

/-!
# The complete interval loader uses height-two pulses

All controls in a call are direct predicates on the seed and header
bits. The three passes over metadata and payload do not compound the
description height.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Partition
set_option synthInstance.maxSize 65536

variable {n m g w S t l : ℕ} {X Y I σ : Type}
  [Fintype X] [DecidableEq X] [Fintype I] [Address I]

theorem literal_printable (v : Bits I) : Code.Printable 1 (literal v) :=
  (load_printable _).onWires _

theorem fill_printable (g : I → Routing.Guard X m) : Code.Printable 2 (fill g) := by
  unfold fill
  apply sweep_printable
  intro i
  exact (g i).control_printable (.cons (Pulse.Printable.flip 1) .nil)

theorem Patch.circuit_printable {C A B : Type} [Fintype C] [Address C] (p : Patch C A B)
    (g : C → Routing.Guard X m) (I : Type) [Fintype I] [Address I] :
    Code.Printable 2 (p.circuit g I) :=
  sweep_printable _ (fun i => (g i).control_printable ((Routing.swapRows_printable I).onWires _))

namespace Block

variable (d : Y → Bits I) (b : Block n X m Y)

theorem paint_printable : Code.Printable 2 (paint d b) :=
  sweep_printable _ (fun i => (b.test i).control_printable
    ((literal_printable (d (b.item i))).onWires _))

theorem compact_printable (w : ℕ) : Code.Printable 2 (compact d b w) := by
  have h := Routing.partition_printable w I b.test
  exact ((h.onWires _).inverse.append ((paint_printable d b).onWires _)).append (h.onWires _)

variable [NeZero n] (l : List (Block n X m Y))

theorem align_printable (I : Type) [Fintype I] [Address I] (w : ℕ) : Code.Printable 2 (align l I w) :=
  ((Routing.countCode_printable w (testAt l)).onWires _).append
    ((Routing.slide_printable (readShift (w:=w)) n I).onWires _)

theorem insert_printable (w : ℕ) : Code.Printable 2 (insert d l b w) := by
  have h := align_printable l I w
  exact (h.append ((compact_printable d b w).onWires _)).append h.inverse

theorem stream_printable (w : ℕ) (t : List (Block n X m Y)) :
    Code.Printable 2 (stream d w l t) := by
  induction t generalizing l with
  | nil => exact .nil
  | cons b t ih =>
    rw [stream]
    exact (insert_printable d b l w).append (ih _)

end Block

namespace Loader

variable [Fintype σ] [NeZero S] (order : σ ≃ Fin (Fintype.card σ))
    (src : σ → Bits (Window.Position w))
    (s : Packed n σ → Routing.Guard X t) (f : Guide S w → Routing.Guard X l)
    (ht : 1 ≤ t) (B : ℕ)

theorem circuit_printable (m g : ℕ) (R : Type) :
    Code.Printable 2 (circuit order src s f ht B m g R) := by
  unfold circuit
  exact (((Block.stream_printable _ _ _ _).onWires _).append
    ((fill_printable f).onWires _)).append
      (((placement n S).circuit_printable (rowTest w) (RecordWires m g)).onWires _)

end Loader

end CoulombDynamics.Workspace.Borrow
