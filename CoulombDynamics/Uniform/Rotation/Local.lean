module

public import CoulombDynamics.Uniform.Rotation.Digits
public import CoulombDynamics.Execution.Source

/-!
# A local replacement keeps the target, controls and support
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open scoped Matrix.Norms.L2Operator
open CoulombDynamics.Frame

variable {b : ℕ} {W : Type}

theorem single_error (a c : Pulse) : ‖single a-single c‖ ≤ ‖a.matrix-c.matrix‖ :=
  restrict_error (Equiv.funUnique (Fin 1) Bit) _ _

theorem pair_error (s : Bit) (a c : Pulse) : ‖pair s a-pair s c‖ ≤ ‖a.matrix-c.matrix‖ :=
  (restrict_error (finTwoArrowEquiv Bit) _ _).trans (conditional_error s _ _)

def original : Instruction W → Pulse
  | .one _ a | .two _ _ _ _ a => a

def replace (i : Instruction W) (a : Pulse) : Instruction W :=
  match i with
  | .one t _ => .one t a
  | .two t c h s _ => .two t c h s a

def approximate (i : Instruction W) (x : Digits b) := replace i x.pulse

theorem support_eq [DecidableEq W] (i : Instruction W) (x : Digits b) :
    (approximate i x).gate.support = i.gate.support := by
  cases i <;> rfl

theorem gate_bound [Fintype W] [DecidableEq W] (i : Instruction W)
    (v : Reading b (original i).angle) :
    ‖(approximate i (pack (original i) v)).gate.eval-i.gate.eval‖ ≤ unitError b := by
  cases i with
  | one t a =>
    exact (place_error (oneWire t) (single _ ) (single a)).trans
      ((single_error _ _).trans (pack_error a v))
  | two t c h s a =>
    exact (place_error (twoWires t c h) (pair s _) (pair s a)).trans
      ((pair_error _ _ _).trans (pack_error a v))

end CoulombDynamics.Uniform.Rotation
