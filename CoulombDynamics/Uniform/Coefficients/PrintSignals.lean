module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Uniform.Coefficients.PrintCoin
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

theorem Wall.phase_printable (n : ℕ) : Code.Printable 1 (phase n) :=
  sweep_printable _ (fun _ => .cons (.sign _) .nil)

theorem Register.test_printable {D I : Type} [Fintype I] [Address I] (e : I ↪ D) (b : Bool) :
    Code.Printable 1 (test e b) := by
  unfold test
  apply Code.Printable.onWires
  split
  · exact Reflection.opposite_printable _
  · exact Reflection.reflect_printable _

namespace SignalPlan

theorem phase_printable (D S : Type) [Fintype S] [Address S] (K : ℕ) :
    Code.Printable 3 (phase D S K) :=
  ((((Wall.phase_printable _).onWires _).control 0).control 0).onWires _

theorem start_printable (h : u.agrees L) (hu : u.cost K ≤ w) (hw : 1 ≤ w)
    (D S : Type) [Fintype S] [Address S] (b : Bool) :
    Code.Printable w (L.start D S b) :=
  (prepare_printable h hu hw D S b).onWires _

theorem reflect_printable (h : u.agrees L) (hu : u.cost K ≤ w) (hw : 1 ≤ w)
    (D S : Type) [Fintype S] [Address S] (b c : Bool) :
    Code.Printable w (L.reflect D S b c) := by
  have ht := prepare_printable h hu hw D S b
  exact ((ht.inverse.onWires _).append ((Register.test_printable _ c).mono hw)).append
    (ht.onWires _)

theorem circuit_printable {D S : Type} [Fintype S] [Address S] [DecidableEq S] [DecidableEq D]
    (h : u.agrees L) (hu : u.cost K ≤ w) (hw : 1 ≤ w)
    {F I : Timed (Bank D S K)} (hf : Program.Printable w F.gates) (hi : Program.Printable w I.gates) :
    Program.Printable w (L.circuit F I).gates := by
  have a := start_printable h hu hw D S
  have r := reflect_printable h hu hw D S
  simp only [circuit,segments,Surround.fill,Timed.serial,Timed.reverse,Timed.sequential]
  exact (a false).compile.append (hf.append ((r true false).compile.append
    (hi.inverse.append ((r false true).compile.append (hf.append (a true).inverse.compile)))))

end SignalPlan

end CoulombDynamics.Partition
