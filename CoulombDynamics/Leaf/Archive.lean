module

public import CoulombDynamics.Leaf.WindowArchive
public import CoulombDynamics.Leaf.ScanArchive

/-!
# One uniform bound for replay of both labelled leaves

The file bound is fixed before a stage, sample, time interval,
window layout or prepared source column is supplied. The two replay
types compare the actual transmitted pulse tags, including wire
positions, with the corresponding factory outputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution

structure ReplayFiles (P : Overhead) where
  window : WindowReplays P
  scan : ScanReplays P

def replayFiles : ReplayFiles archiveBudget := ⟨archiveWindow,archiveScan⟩

theorem archived_leaves : PrintWindow windowBudget ∧ FinalTime.PrintScan scanBudget ∧
    Nonempty (ReplayFiles archiveBudget) :=
  ⟨certified_window,certified_scan,⟨replayFiles⟩⟩

end CoulombDynamics.Leaf
