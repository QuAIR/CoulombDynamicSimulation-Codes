module

public import CoulombDynamics.Endpoints.Builder.Certificate
public import CoulombDynamics.Endpoints.Direct
public import CoulombDynamics.Endpoints.Full
public import CoulombDynamics.Workspace.Borrow.WalkOutput

/-!
# Compiling all final-time modes at fixed spin and source constants
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Builder

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Workspace.Borrow CoulombDynamics.Partition

variable {g C c : ℕ} {leaf u scan : Overhead}

/-- Public compilation uses fixed overheads for all instances, accuracy
requests and scalar readings. -/
theorem algorithms (hp : Leaf.PrintWindow leaf) (hd : Window.Printed leaf u)
    (hs : PrintScan scan) (hg : 1 ≤ g) (C : ℕ) :
    (∃ r, LabelledFamily .full g C r) ∧
    (∃ r, LabelledFamily .scan g C r) ∧
    (∀ c, ∃ r, PairFamily g C c r) ∧
    ∃ r, FermionFamily g C r := by
  obtain ⟨t,ht⟩ := labelled (hs.steps hg C)
  have hpairs (c : ℕ) : ∃ r, PairFamily g C c r := by
    obtain ⟨b,s,v,h⟩ := generated_borrowed hp hd hg C c
    exact pairs h ht
  obtain ⟨r,hr⟩ := hpairs 3
  exact ⟨labelled (Full.steps hp hd hg C),⟨t,ht⟩,hpairs,_,fermions hr ht⟩

end CoulombDynamics.FinalTime.Builder
