module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.TagSegment
public import CoulombDynamics.Leaf.Stream.Circuit
public import CoulombDynamics.Leaf.LabelRecovered

/-!
# Emitting labelled instructions for an entire recovered segment
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Query

open Execution Workspace

set_option synthInstance.maxSize 2048

variable {D A : Type} [Fintype D] [Address D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
    {b n r d t w : ℕ} {Q : Code (Cell D A b)}

/-- The extra 50 units cover constructors and empty leaves, so the
same polynomial that pays for physical gates bounds the local memory. -/
def circuitTag (x : TagWalk n r d t Q) (ht : 1 ≤ t) (q : ℕ)
    (hw : width (Fintype.card A) b q ≤ w) :
    TagWalk n (gates (Fintype.card A) b q (r+50)+50) (d+2*(q+4)+20) (t+1)
      (circuit Q q hw) :=
  (Layout.recoverTag x ht (q+4) (q+4)).embed (Exact.link _ _ _
    ((Layout.width_recovered Q (q+4) (q+4)).trans hw))

end CoulombDynamics.Leaf.Query
