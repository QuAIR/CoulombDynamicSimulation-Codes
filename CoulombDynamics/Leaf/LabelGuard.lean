module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.LabelRecovered
public import CoulombDynamics.Leaf.ControlCost

/-!
# Finite parameter descriptions for a guarded window

The final enable adds just one control to the recovered segment.
The width of the signed phase word is already charged inside the
checked budget.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace
open Function.Embedding
set_option synthInstance.maxSize 2048

namespace Guard

variable {D A : Type} [Fintype A] [Address A] {k w : ℕ} {p : Code (D ⊕ A)}

def dispatch_labelled (i : D) (hp : Code.Labelled w p) (hk : Fintype.card A + 1 ≤ k) :
    Code.Labelled (w+1) (dispatch i p hk) := by
  have hc : Code.Labelled (w+1) (copy (W:=D ⊕ A) (.inl i)) :=
    .cons (Pulse.Label.flip _) .nil
  exact ((hc.append (hp.control 1)).append hc.inverse).onWires _

end Guard

namespace WindowSpec

variable {n m g q b w d s R Q H a k : ℕ} {z : FinalTime.Stage}

def labelled (A : RawScheme (Branch.WindowData.Port z n m g q w d s R) a)
    (hw : Query.width (Fintype.card (workspace A)) d Q ≤ k) :
    Code.Labelled (s+a+1+1) (recovered A Q hw) :=
  Query.circuit_labelled
    (Query.addressed_labelled (A.protect.labelled s (direction z n m g q w d s R))
      (Nat.succ_pos _)) (Nat.succ_pos _) Q hw

end WindowSpec
end CoulombDynamics.Leaf
