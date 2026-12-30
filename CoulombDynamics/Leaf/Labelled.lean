module

public import CoulombDynamics.Leaf.LabelScan
public import CoulombDynamics.Leaf.LabelWindow
public import CoulombDynamics.Leaf.TagResources
public import CoulombDynamics.Leaf.TagPayload
public import CoulombDynamics.Leaf.TagConstants

/-!
# The two labelled query generators

The stream can be read with or without the rational labels. Applying
its interpreter gives exactly the original physical program, including
when the consumer asks for the adjoint.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Uniform
open CoulombDynamics.Model CoulombDynamics.Frame

namespace TagWalk
variable {I : Type} {n r d t n' r' d' : ℕ} {p : Code I}

theorem erase (x : TagWalk n r d t p) : x.annotated.code.emit.map Tagged.op = p :=
  (x.annotated.labelled x.walk).decode

theorem same_program (x : TagWalk n r d t p) (y : Uniform.Walk n' r' d' p) :
    x.annotated.code.emit.map Tagged.gate = Code.compile y.code.emit := by
  rw [y.emit]
  exact (x.annotated.labelled x.walk).compile.decode

theorem same_inverse (x : TagWalk n r d t p) (y : Uniform.Walk n' r' d' p) :
    x.adjoint.annotated.code.emit.map Tagged.gate = Code.compile y.adjoint.code.emit :=
  x.adjoint.same_program y.adjoint

end TagWalk

theorem certified_window : PrintWindow windowBudget :=
  labelWindowFactory.windowFactory.printWindow

theorem certified_scan : FinalTime.PrintScan scanBudget :=
  labelScanFactory.scanFactory.printScan

end CoulombDynamics.Leaf
