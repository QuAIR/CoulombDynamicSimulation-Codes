module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.LabelHadamard
public import CoulombDynamics.Leaf.ControlCost
public import CoulombDynamics.Workspace.LabelTable
public import CoulombDynamics.Workspace.LabelPhase

/-!
# Generating sources for path queries and time controls

The only query-specific pulse parameters are multiples of a dyadic
step. Uniform preparation uses a fixed probability of one half. Each
additional coherent control costs at most one extra bit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace
open Function.Embedding
set_option synthInstance.maxSize 2048

def Scheme.labelled {I : Type} [Fintype I] [Address I] [DecidableEq I] {b : ℕ} (p : Scheme I b)
    (s : ℕ) (r : I → Bool) : Code.Labelled (s+b+1) (p.check s r).circuit := by
  have hu := p.angle.kick_labelled
    ((signedPhase_labelled b (binary_step_labelled s)).mono (Nat.le_succ _)) (Nat.succ_pos _)
  exact (hu.onWires _).append (((Partial.circuit_labelled _ _ _).mono (Nat.succ_pos _)).onWires _)

namespace Query

variable {D A W : Type} {b w : ℕ}

def addressed_labelled [Fintype W] [Address W] {p : Code (((D ⊕ Fin b) ⊕ W) ⊕ A)}
    (h : Code.Labelled w p) (hw : 1 ≤ w) :
    Code.Labelled w (addressed p) := by
  have ha : Code.Labelled w (prepare ((D ⊕ Fin b) ⊕ A) W) :=
    ((hadamard_labelled W).mono hw).onWires _
  exact (((ha.append (h.onWires _)).append ha.inverse).onWires _).onWires _

variable {p : Code (Cell D A b)}

def timed_labelled (h : Code.Labelled w p) (hw : 1 ≤ w) :
    Code.Labelled w (timed p) := by
  have hc : Code.Labelled w (copy D A b) := ((load_labelled _).mono hw).onWires _
  exact (hc.append (h.onWires _)).append hc.inverse

def controlled_labelled (h : Code.Labelled w p) (hw : 1 ≤ w) :
    Code.Labelled (w+1) (controlled p) :=
  (((timed_labelled h hw).control 1).onWires _).onWires _

variable [Fintype D] [Address D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]

def step_labelled (h : Code.Labelled w p) (hw : 1 ≤ w) {k : ℕ}
    (i : Fin (k+1)) (c : ℕ) : Code.Labelled (w+1) (step p i c).code :=
  (Sampling.step k b c i).conditional_labelled (controlled_labelled h hw) (Nat.succ_pos _)

end Query
end CoulombDynamics.Leaf
