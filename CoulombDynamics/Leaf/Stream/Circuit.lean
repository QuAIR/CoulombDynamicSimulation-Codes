module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Stream.Segment

/-!
# Generating an entire recovered short segment from its path circuit
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Leaf.Query

open Execution Workspace

set_option synthInstance.maxSize 2048

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
    {b n r d w : ℕ} {Q : Code (Cell D A b)}

/-- The extra 50 units cover constructors and empty leaves, so the
same polynomial that pays for physical gates bounds the local memory. -/
def circuitWalk (x : Uniform.Walk n r d Q) (q : ℕ)
    (hw : width (Fintype.card A) b q ≤ w) :
    Uniform.Walk n (gates (Fintype.card A) b q (r+50)+50) (d+2*(q+4)+20)
      (circuit Q q hw) :=
  (Layout.recoverWalk x (q+4) (q+4)).embed (Exact.link _ _ _
    ((Layout.width_recovered Q (q+4) (q+4)).trans hw))

end CoulombDynamics.Leaf.Query
