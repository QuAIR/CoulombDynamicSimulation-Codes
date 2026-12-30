module

public import CoulombDynamics.Endpoints.Maker.Sectors
public import CoulombDynamics.Workspace.Borrow.MarkedOutput

/-!
# The labelled, recursively scheduled short step for borrowed registers
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform CoulombDynamics.Partition

open Workspace.Borrow

variable {g : ℕ} {leaf : Overhead}

def borrow (hp : Leaf.LabelWindowFactory leaf) (hg : 1 ≤ g) (C c : ℕ) :
    let v := Window.Driver.printBudget leaf
    Borrower g C c treeFrequency (factor g C c v)
      (Bounds.cutoff (paletteBase g C c v)) (generatedRate g C c v) := by
  intro v n m L Q a p T ε hi hL ht hs k hc hk t h z _
  have hi' := hi.indices t (Q:=Q) (a:=a) (by rwa [hL])
  have hr := t.records_bounds hi.electrons hi.admissible
  exact marked_short hp (Window.Driver.addressed leaf) le_rfl z t h hi.electrons hi.cutoff hg
    (by unfold frameOrder; omega) ht.order ht.bits ht.ge hi'.1 hi'.2.1 hi'.2.2
    ((by decide : 1 ≤ 2).trans hr.1) hr.2 hs hk hc

end CoulombDynamics.FinalTime.Maker
