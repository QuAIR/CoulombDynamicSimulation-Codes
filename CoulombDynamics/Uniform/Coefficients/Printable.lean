module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Uniform.Coefficients.PrintSignals

/-!
# Polynomial budgets for the inner and outer signal circuits
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Partition

open Execution Workspace CoulombDynamics.Uniform CoulombDynamics.Uniform.Coefficients

namespace SignalPlan

open ColorWord Overhead
set_option synthInstance.maxSize 2048

variable {Q B K w : ℕ}

def innerWidth : Overhead := Coefficients.price (32*Overhead.input) (64*Overhead.input) + 3

def outerWidth (B K : ℕ) := (Coefficients.outer B).cost K + 3

theorem outerWidth_le (B : Overhead) (hQ : 4 ≤ Q) :
    outerWidth (B Q) (innerCount Q) ≤ (Coefficients.price B 64 + 3) Q :=
  Nat.add_le_add_right (outer_bound B hQ) 3

theorem inner_start_printable (hQ : 4 ≤ Q) (D S : Type) [Fintype S] [Address S] (b : Bool) :
    Code.Printable (innerWidth Q) ((inner hQ).start D S b) :=
  start_printable (Settings.inner_agrees hQ)
    ((inner_bound hQ).trans (Nat.le_add_right _ 3))
    ((by decide : 1 ≤ 3).trans (Nat.le_add_left _ _)) D S b

theorem inner_reflect_printable (hQ : 4 ≤ Q) (D S : Type) [Fintype S] [Address S] (b c : Bool) :
    Code.Printable (innerWidth Q) ((inner hQ).reflect D S b c) :=
  reflect_printable (Settings.inner_agrees hQ)
    ((inner_bound hQ).trans (Nat.le_add_right _ 3))
    ((by decide : 1 ≤ 3).trans (Nat.le_add_left _ _)) D S b c

theorem outer_circuit_printable {D S : Type} [Fintype S] [Address S] [DecidableEq S] [DecidableEq D]
    (hB : 2 ≤ B) (hK : 0 < K) {u : Timed (Bank D S K)}
    (hu : Program.Printable w u.gates) :
    Program.Printable (max w (outerWidth B K)) (outerCircuit hB hK u).gates := by
  have hw : 3 ≤ max w (outerWidth B K) := (Nat.le_add_left 3 _).trans (le_max_right _ _)
  have hs := (hu.mono (le_max_left w (outerWidth B K))).append
    ((phase_printable D S K).mono hw).compile
  exact circuit_printable (Settings.outer_agrees hB hK)
    ((Nat.le_add_right _ 3).trans (le_max_right _ _)) ((by decide : 1 ≤ 3).trans hw) hs hs

end SignalPlan

end CoulombDynamics.Partition
