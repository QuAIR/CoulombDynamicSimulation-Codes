module

public import CoulombDynamics.Leaf.PrintRecovered
public import CoulombDynamics.Leaf.DirectOverhead

/-!
# Finite parameter descriptions for a streamed scan

The loaded address is written by a Boolean network. Both physical
scans use fixed-width controlled bit operations and the local phase
network uses a single signed dyadic step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame



open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}



namespace Direct

variable {H R : ℕ} {u δ : ℝ} {h : 0 < r.beta}

namespace Guide

attribute [local instance] replicaAddr

variable (c : Guide z r n m q s R) {a Q k : ℕ}

theorem load_printable (g d : ℕ) : Code.Printable 2 (c.load g d) := by
  have ha := c.address.xorOut_printable.mono (by decide : 1 ≤ 2)
  have hq := Cache.gather_printable (electrons n r c.fits) (RecordWires m g) (binarySize (q+1))
  have hs := Cache.classical_printable (labels n r c.fits) (metadata n R r) (binarySize (q+1))
  exact ((ha.onWires Dock.setup).append (hq.onWires Dock.quantum)).append (hs.onWires Dock.source)

variable (A : RawScheme (Port z r n m g q d s R) a)

theorem query_printable :
    Code.Printable (s+a+2) (c.query A) := by
  have h := (A.protect.printable s (direction z r n m g q d s R)).mono (Nat.le_succ _)
  have hload : Code.Printable (s+a+2)
      ((c.stage g d).load (checked A).Aux) :=
    ((c.load_printable g d).mono (by omega)).onWires _
  exact ((hload.append (h.onWires (Exact.insert (c.tap g d) _))).append
    hload.inverse).onWires (Staging.link _ _ _)

theorem circuit_printable (hw : Query.width (Fintype.card (c.workspace A)) d Q ≤ k) :
    Code.Printable (s+a+2+1) (c.circuit A Q hw) :=
  Query.circuit_printable (Query.addressed_printable (c.query_printable A)
    (by omega)) (by omega) Q hw

end Guide

namespace Job

theorem printable {P : Overhead} (j : Job) (h : j.printBits ≤ P j.H)
    (hw : j.need ≤ P j.H) :
    Code.Printable (P j.H) (j.c.circuit j.A j.Q hw) := by
  have ha : j.a ≤ (Guide.checked j.A).budget := by
    rw [Checked.budget]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  exact (j.c.circuit_printable j.A hw).mono (by unfold printBits s at h; omega)

end Job
end Direct
end CoulombDynamics.Leaf
