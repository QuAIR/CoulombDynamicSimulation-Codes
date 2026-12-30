module

public import CoulombDynamics.Leaf.TimerArchive
public import CoulombDynamics.Leaf.IndexedEngine
public import CoulombDynamics.Leaf.WindowEngine

/-!
# Capturing the two physical path engines

The window driver and the driver using an indexed source column
share the same timer image. Their numerical tables reproduce the
circuits chosen in the labelled generators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}

open CoulombDynamics.Uniform
namespace Branch.Access

variable {X : Type*} {D I : Type} {E : X → I → ℤ} {a H : ℕ}
  {B : X → Branch z r n m g q w d s} {v v' : X → Bits D}
  {u δ : ℝ} {h : 0 < r.beta} {y : X → Config n m g}
  {c l R t : ℕ}
variable (ha : Access H R a c l B v v' y) (hs : Shape r n m q w d s H)
  (idx : Direct.RecordCount r n)
include ha hs idx

variable [Fintype D] [Execution.Address D] [DecidableEq D]

omit idx in
def archive (hm : ∀ i, (B i).Moves h u δ (y i))
    (hr : r.records n ≤ 2^t) (hw : b+t+2 ≤ R) (hu : RationalWord H u) (hd : RationalWord H δ) :
    Timer.Archive q (precision H) (Tape.readCost (span H) 1)
      (bodyCost H q b d s R a c (bandsNeeded n m)) (initCost H c) (endCost H l s) s
      (ha.engine hs hm hr hw hu hd).val := by
  simp only [engine]
  apply Timer.Archive.record

def bankArchive (hm : ∀ i, (B i).Moves h u δ (y i))
    (hr : r.records n ≤ 2^t) (hw : b+t+2 ≤ R) (hu : RationalWord H u) (hd : RationalWord H δ) :
    Timer.Archive q (precision H) (Tape.readCost (span H) 1)
      (bodyCost H q b d s R a c (bandsNeeded n m)) (initCost H c) (endCost H l s) s
      (ha.bankEngine hs idx hm hr hw hu hd).val := by
  simp only [bankEngine]
  apply Timer.Archive.record

end Branch.Access

namespace Direct.RecordCount

variable {H R : ℕ} {u δ : ℝ} {h : 0 < r.beta}
variable (idx : RecordCount r n)

include idx in
def archive (z : FinalTime.Stage) (h : 0 < r.beta) (g : ℕ)
    (hs : Branch.Shape r n m q (r.records n) d s H) {t : ℕ}
    (hr : r.records n ≤ 2^t) (hR : b+t+2 ≤ R) (hu : RationalWord H u) (hd : RationalWord H δ) :
    Timer.Archive q (Branch.precision H) (Tape.readCost (Branch.span H) 1)
      (Branch.bodyCost H q b d s R (H+1) 1 (bandsNeeded n m)) (Branch.initCost H 1)
      (Branch.endCost H (Branch.storeCost H 1+1) s) s
      (idx.engine z h g hs hr hR hu hd).val := by
  simp only [engine]
  apply Branch.Access.bankArchive

end Direct.RecordCount

namespace Branch.WindowData
open scoped Classical
variable {R H t : ℕ} {u δ : ℝ} {h : 0 < r.beta}

def archive (z : FinalTime.Stage) (h : 0 < r.beta) (g : ℕ)
    (hs : Shape r n m q w d s H) (hw : 0 < w) (hr : r.records n ≤ 2^t)
    (hR : b+t+2 ≤ R) (hu : RationalWord H u) (hd : RationalWord H δ) :
    Timer.Archive q (precision H) (Tape.readCost (span H) 1)
      (bodyCost H q b d s R (headerCost R) (readCost H R q w) (bandsNeeded n m))
      (initCost H (readCost H R q w)) (endCost H (writeCost H R q w) s) s
      (engine z h g hs hw hr hR hu hd).val := by
  simp only [engine]
  apply Access.archive

end Branch.WindowData
end CoulombDynamics.Leaf
