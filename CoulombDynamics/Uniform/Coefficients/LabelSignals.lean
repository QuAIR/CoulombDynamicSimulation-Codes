module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Uniform.Coefficients.LabelCoin
public import CoulombDynamics.Partition.OuterCircuit

/-!
# Finite descriptions of all reflections and the three signal calls
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Partition

open Execution Workspace CoulombDynamics.Uniform CoulombDynamics.Uniform.Coefficients

variable {w K : ℕ} {u : Settings} {L : SignalPlan K}
set_option synthInstance.maxSize 2048

def Wall.phase_one (n : ℕ) : Code.Labelled 1 (phase n) :=
  sweep_labelled _ (fun _ => .cons (.sign _) .nil)

def Register.test_labelled {D I : Type} [Fintype I] [Address I] (e : I ↪ D) (b : Bool) :
    Code.Labelled 1 (test e b) := by
  unfold test
  apply Code.Labelled.onWires
  split
  · exact Reflection.opposite_labelled _
  · exact Reflection.reflect_labelled _

namespace SignalPlan

def phase_labelled (D S : Type) [Fintype S] [Address S] (K : ℕ) :
    Code.Labelled 3 (phase D S K) :=
  ((((Wall.phase_one _).onWires _).control 0).control 0).onWires _

def start_labelled (h : u.agrees L) (hu : u.cost K ≤ w) (hw : 1 ≤ w)
    (D S : Type) [Fintype S] [Address S] (b : Bool) :
    Code.Labelled w (L.start D S b) :=
  (prepare_labelled h hu hw D S b).onWires _

def reflect_labelled (h : u.agrees L) (hu : u.cost K ≤ w) (hw : 1 ≤ w)
    (D S : Type) [Fintype S] [Address S] (b c : Bool) :
    Code.Labelled w (L.reflect D S b c) := by
  let ht := prepare_labelled h hu hw D S b
  exact ((ht.inverse.onWires _).append ((Register.test_labelled _ c).mono hw)).append
    (ht.onWires _)

def circuit_labelled {D S : Type} [Fintype S] [Address S] [DecidableEq S] [DecidableEq D]
    (h : u.agrees L) (hu : u.cost K ≤ w) (hw : 1 ≤ w)
    {F I : Timed (Bank D S K)} (hf : Program.Labelled w F.gates) (hi : Program.Labelled w I.gates) :
    Program.Labelled w (L.circuit F I).gates := by
  let a := start_labelled h hu hw D S
  let r := reflect_labelled h hu hw D S
  simp only [circuit,segments,Surround.fill,Timed.serial,Timed.reverse,Timed.sequential]
  exact (a false).compile.append (hf.append ((r true false).compile.append
    (hi.inverse.append ((r false true).compile.append (hf.append (a true).inverse.compile)))))

end SignalPlan

end CoulombDynamics.Partition
