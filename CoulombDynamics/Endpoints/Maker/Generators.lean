module

public import CoulombDynamics.Endpoints.Maker.Borrow
public import CoulombDynamics.Endpoints.Maker.Full
public import CoulombDynamics.Endpoints.Maker.Scan
public import CoulombDynamics.Leaf.Labelled

/-!
# Closed uniform generators at fixed spin and source constants
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open CoulombDynamics.Partition Workspace.Borrow

variable {g : ℕ}

theorem fullGenerator (hg : 1 ≤ g) (C : ℕ) :
    ∃ r, Nonempty (All g C .full r) := by
  let v := Window.Driver.printBudget Leaf.windowBudget
  obtain ⟨c,hc⟩ := enough_exists C treeFrequency (Full.factor C g v)
  exact ⟨_,⟨full Leaf.labelWindowFactory hg hc⟩⟩

theorem scanGenerator (hg : 1 ≤ g) (C : ℕ) :
    ∃ r, Nonempty (All g C .scan r) := by
  obtain ⟨a,ha⟩ := enough_exists C (scanFrequency C) (scanFactor C g Leaf.scanBudget)
  exact ⟨_,⟨scan Leaf.labelScanWithBank hg ha⟩⟩

theorem templateGenerator (hg : 1 ≤ g) (C c : ℕ) :
    ∃ r, Nonempty (Template g C c r) := by
  let v := Window.Driver.printBudget Leaf.windowBudget
  obtain ⟨_,⟨d⟩⟩ := scanGenerator hg C
  obtain ⟨b,hb⟩ := enough_exists C treeFrequency (factor g C c v)
  exact ⟨_,⟨template (borrow Leaf.labelWindowFactory hg C c) hb d⟩⟩

theorem pairGenerator (hg : 1 ≤ g) (C c : ℕ) :
    ∃ r, Nonempty (Pairs g C c r) := by
  obtain ⟨_,⟨v⟩⟩ := templateGenerator hg C c
  exact ⟨_,⟨pairs v⟩⟩

/-- No supplied list or pair directory occurs in this branch. -/
theorem fermionGenerator (hg : 1 ≤ g) (C : ℕ) :
    ∃ r, Nonempty (Fermions g C r) := by
  obtain ⟨_,⟨v⟩⟩ := templateGenerator hg C 3
  obtain ⟨_,⟨d⟩⟩ := scanGenerator hg C
  exact ⟨_,⟨fermions v d⟩⟩

/-- The four algorithms share one pair of leaf factories. All choices of
polynomial bounds are made before any physical constants, sample answers
or instance dimensions are received. -/
theorem generators (hg : 1 ≤ g) (C : ℕ) :
    (∃ r : Overhead, Nonempty (All g C .full r)) ∧
    (∃ r : Overhead, Nonempty (All g C .scan r)) ∧
    (∀ c, ∃ r : Overhead, Nonempty (Pairs g C c r)) ∧
    ∃ r : Overhead, Nonempty (Fermions g C r) := by
  exact ⟨fullGenerator hg C, scanGenerator hg C, pairGenerator hg C, fermionGenerator hg C⟩

end CoulombDynamics.FinalTime.Maker
