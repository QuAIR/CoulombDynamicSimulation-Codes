module

public import CoulombDynamics.Partition.MarkedTransit
public import CoulombDynamics.Partition.MarkedRun
public import CoulombDynamics.Partition.WindowLabels

/-!
# A deterministic instruction reader for the physical tree

The only external program is the small leaf solver. All other source
labels are read from fixed network, routing and preparation routines.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution ColorWord CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable {N Q P H m g w S : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w)

def labels (u : Overhead) (hv : printBudget leaf H ≤ u H) (t : Program.Labelled (leaf H) C.table) :
    C.LocalLabels (u H) := by
  have he : SignalPlan.innerWidth Q ≤ SignalPlan.innerWidth H :=
    SignalPlan.innerWidth.monotone C.room.Qle
  change budget leaf H + leaf H + SignalPlan.innerWidth H + 2 ≤ u H at hv
  have hw : 2 ≤ u H := by omega
  have hi : SignalPlan.innerWidth Q+1 ≤ u H := by omega
  have h₁ : 1 ≤ u H := by omega
  have ha : leaf H ≤ u H := by omega
  exact {
    leaves := fun S hS hs =>
      LeafTransfer.markLeaves C.room leaf C.length (C.small hs) hS C.modes C.grid hw (t.mono ha)
    load := by
      intro S R inst hw' hr
      exact (Dispatch.markLoad C.room hw' hr C.modes C.grid).mono hw
    phase := by
      intro S R inst
      exact (markPhase C.room S R m g).mono h₁
    heads := fun S hS => (markHeads C.room S m g hS).mono h₁
    wake := fun S hS b => (markWake C.room S m g hS b).mono hi
    pulse := fun S hS b c => (markPulse C.room S m g hS b c).mono hi
  }

def marked (u : Overhead) (hS : 0 < S) (hs : S ≤ 2*N)
    (hv : printBudget leaf H ≤ u H) (t : Program.Labelled (leaf H) C.table) :
    Marked (u H) (C.walk u hS hs ((budget_le_printBudget leaf H).trans hv)).code :=
  (C.labels u hv t).paired u hS hs ((budget_le_printBudget leaf H).trans hv)

def issueTag (u : Overhead) (hS : 0 < S)
    (hv : printBudget leaf H ≤ u H) (t : Program.Labelled (leaf H) C.table) (k : ℕ) :
    Stream.Cursor.Dispatch (Tagged (Registers u H S w m g) (u H)) :=
  (C.labels u hv t).readPacked u hS k

variable (u : Overhead) (hS : 0 < S) (hs : S ≤ 2*N)
  (hv : printBudget leaf H ≤ u H) (t : Program.Labelled (leaf H) C.table)

theorem issueTag_eq {k : ℕ} (hk : k < 2^Walk.cursorBits S (u H) (u H)) :
    C.issueTag u hS hv t k = (C.marked u hS hs hv t).port.ask (Walk.radix S (u H)) false k :=
  (C.labels u hv t).readPacked_eq u hS hs ((budget_le_printBudget leaf H).trans hv) hk

include hs in
theorem issueTag_gate {k : ℕ} (hk : k < 2^Walk.cursorBits S (u H) (u H)) :
    (C.issueTag u hS hv t k).map Tagged.gate = C.issue u S k :=
  (C.labels u hv t).same_gate u hS hs ((budget_le_printBudget leaf H).trans hv) hk

end CoulombDynamics.Partition.Window.Driver
