module

public import CoulombDynamics.Partition.MarkedStack

/-!
# A packed consumer for labelled instructions

The receiver gets the rational source words during the same visits as
the gates. The source and physical programs have identical lengths and
all active-step counts, including the idle events used for backtracking.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver.LocalLabels

open Execution Macro ColorWord CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {N Q P H m g w S z k : ℕ} {leaf : Overhead} {β : Type}
  {C : Driver leaf N Q P H m g w} (a : C.LocalLabels z) (u : Overhead)
  (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H)

def source : Program.Labelled z (C.resolve u S) :=
  (a.paired u hS hs hv).labelled (C.walk u hS hs hv)

def sourceWalk : Walk S (u H) (u H) (a.source u hS hs hv).tags :=
  (a.paired u hS hs hv).walk (C.walk u hS hs hv)

theorem active :
    (a.sourceWalk u hS hs hv).activeSteps = (C.walk u hS hs hv).activeSteps := by
  have h := (a.paired u hS hs hv).decode
  have he := congrArg Stream.visits h
  rw [Stream.visits_map] at he
  change 2*(a.paired u hS hs hv).code.visits + (a.source u hS hs hv).tags.length - 1 = _
  rw [he,Program.Labelled.length]
  rfl

def run (consume : β → Tagged (Registers u H S w m g) z → β) (j : ℕ) (b : β) :=
  Macro.pump (a.readPacked u hS) consume j 1 b

theorem run_eq (consume : β → Tagged (Registers u H S w m g) z → β) (j : ℕ) (b : β) :
    a.run u hS consume j b = (a.sourceWalk u hS hs hv).feed consume j b := by
  let t := a.sourceWalk u hS hs hv
  have hx (k : ℕ) (hk : k < 2^Walk.cursorBits S (u H) (u H)) :
      a.readPacked u hS k = Stream.Cursor.dispatch (Walk.radix S (u H)) t.code k := by
    rw [a.readPacked_eq u hS hs hv hk,Stream.Port.correct]
    rfl
  change Macro.pump _ _ _ _ _ = Stream.Cursor.drive _ t.code _ _ _ _
  rw [← pump_dispatch]
  induction j with
  | zero => rfl
  | succ j ih =>
    have hk := t.feed_bank consume b j
    rw [Walk.feed,← pump_dispatch] at hk
    rw [pump_succ,pump_succ,ih]
    simp only [hx _ hk]

theorem run_source (consume : β → Tagged (Registers u H S w m g) z → β) (b : β) :
    a.run u hS consume (Walk.fuel S (u H)) b =
      ((a.source u hS hs hv).tags.foldl consume b,0) :=
  (a.run_eq u hS hs hv consume _ b).trans ((a.sourceWalk u hS hs hv).feed_eq consume b)

include hs hv in
theorem run_gates (consume : β → Gate (Registers u H S w m g) → β) (b : β) :
    a.run u hS (fun x t => consume x t.gate) (Walk.fuel S (u H)) b =
      ((C.resolve u S).foldl consume b,0) := by
  rw [a.run_source u hS hs hv]
  conv_rhs => rw [← (a.source u hS hs hv).decode,List.foldl_map]

theorem progress (consume : β → Tagged (Registers u H S w m g) z → β) (j : ℕ) (b : β) :
    (a.run u hS consume j b).2 < 2^Walk.cursorBits S (u H) (u H) ∧
    ((a.run u hS consume j b).2 ≠ 0 ↔ j < (C.walk u hS hs hv).activeSteps) := by
  rw [a.run_eq u hS hs hv,← a.active u hS hs hv]
  exact ⟨(a.sourceWalk u hS hs hv).feed_bank consume b j,
    (a.sourceWalk u hS hs hv).active_iff consume b j⟩

end CoulombDynamics.Partition.Window.Driver.LocalLabels
