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

/-- The four algorithms share one pair of leaf factories. All choices of
polynomial bounds are made before any physical constants, sample answers
or instance dimensions are received. -/
theorem generators (hg : 1 ≤ g) (C : ℕ) :
    (∃ r : Overhead, Nonempty (All g C .full r)) ∧
    (∃ r : Overhead, Nonempty (All g C .scan r)) ∧
    (∀ c, ∃ r : Overhead, Nonempty (Pairs g C c r)) ∧
    ∃ r : Overhead, Nonempty (Fermions g C r) := by
  let v := Window.Driver.printBudget Leaf.windowBudget
  obtain ⟨a,ha⟩ := enough_exists C (scanFrequency C) (scanFactor C g Leaf.scanBudget)
  let d : All g C .scan (Builder.price C a (scanFrequency C)
      (scanFactor C g Leaf.scanBudget) (scanWork C g Leaf.scanBudget)) :=
    scan Leaf.labelScanWithBank hg ha
  have hpairs (c : ℕ) : ∃ r, Nonempty (Pairs g C c r) := by
    obtain ⟨b,hb⟩ := enough_exists C treeFrequency (factor g C c v)
    exact ⟨_,⟨pairs (borrow Leaf.labelWindowFactory hg C c) hb d⟩⟩
  obtain ⟨c,hc⟩ := enough_exists C treeFrequency (Full.factor C g v)
  obtain ⟨r,⟨y⟩⟩ := hpairs 3
  exact ⟨⟨_,⟨full Leaf.labelWindowFactory hg hc⟩⟩,⟨_,⟨d⟩⟩,hpairs,_,⟨fermions y d⟩⟩

end CoulombDynamics.FinalTime.Maker
