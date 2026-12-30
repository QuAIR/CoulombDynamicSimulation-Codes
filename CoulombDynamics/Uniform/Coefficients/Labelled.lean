module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Uniform.Coefficients.Printable
public import CoulombDynamics.Uniform.Coefficients.LabelSignals

/-!
# Finite descriptions of both coefficient schedules
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Partition

open Execution Workspace CoulombDynamics.Uniform CoulombDynamics.Uniform.Coefficients

namespace SignalPlan

open ColorWord Overhead
set_option synthInstance.maxSize 2048

variable {Q B K w : ℕ}

def inner_start_labelled (hQ : 4 ≤ Q) (D S : Type) [Fintype S] [Address S] (b : Bool) :
    Code.Labelled (innerWidth Q) ((inner hQ).start D S b) :=
  start_labelled (Settings.inner_agrees hQ)
    ((inner_bound hQ).trans (Nat.le_add_right _ 3))
    ((by decide : 1 ≤ 3).trans (Nat.le_add_left _ _)) D S b

def inner_reflect_labelled (hQ : 4 ≤ Q) (D S : Type) [Fintype S] [Address S] (b c : Bool) :
    Code.Labelled (innerWidth Q) ((inner hQ).reflect D S b c) :=
  reflect_labelled (Settings.inner_agrees hQ)
    ((inner_bound hQ).trans (Nat.le_add_right _ 3))
    ((by decide : 1 ≤ 3).trans (Nat.le_add_left _ _)) D S b c

def outer_start_labelled (hB : 2 ≤ B) (hK : 0 < K) (D S : Type) [Fintype S] [Address S] (b : Bool) :
    Code.Labelled (outerWidth B K) ((outer hB hK).start D S b) :=
  start_labelled (Settings.outer_agrees hB hK) (Nat.le_add_right _ 3)
    ((by decide : 1 ≤ 3).trans (Nat.le_add_left _ _)) D S b

def outer_reflect_labelled (hB : 2 ≤ B) (hK : 0 < K) (D S : Type) [Fintype S] [Address S] (b c : Bool) :
    Code.Labelled (outerWidth B K) ((outer hB hK).reflect D S b c) :=
  reflect_labelled (Settings.outer_agrees hB hK) (Nat.le_add_right _ 3)
    ((by decide : 1 ≤ 3).trans (Nat.le_add_left _ _)) D S b c

def outer_circuit_labelled {D S : Type} [Fintype S] [Address S] [DecidableEq S] [DecidableEq D]
    (hB : 2 ≤ B) (hK : 0 < K) {u : Timed (Bank D S K)}
    (hu : Program.Labelled w u.gates) :
    Program.Labelled (max w (outerWidth B K)) (outerCircuit hB hK u).gates := by
  have hw : 3 ≤ max w (outerWidth B K) := (Nat.le_add_left 3 _).trans (le_max_right _ _)
  let hs := (hu.mono (le_max_left w (outerWidth B K))).append
    ((phase_labelled D S K).mono hw).compile
  exact circuit_labelled (Settings.outer_agrees hB hK)
    ((Nat.le_add_right _ 3).trans (le_max_right _ _)) ((by decide : 1 ≤ 3).trans hw) hs hs

end SignalPlan

end CoulombDynamics.Partition
