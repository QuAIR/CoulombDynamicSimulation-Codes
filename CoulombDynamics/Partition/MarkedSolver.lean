module

public import CoulombDynamics.Partition.MarkedDriver
public import CoulombDynamics.Partition.MarkedPhysical

/-!
# A window solver with synchronized, bounded source access

The input is one short leaf program with its numerical labels. The
network and tree readers are fixed by the driver. The analytic estimate
is stated for the compilation of exactly the instructions delivered to
the receiver. The last clause permits nesting in either direction.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution Driver ColorWord CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {N Q P H m g w S : ℕ} {leaf : Overhead}

theorem marked_solver (C : Driver leaf N Q P H m g w) (hS : 0 < S) (hs : S ≤ 2*N)
    (t : Program.Labelled (leaf H) C.table) :
    let u := printBudget leaf
    let x := C.walk u hS hs (budget_le_printBudget leaf H)
    let a := C.marked u hS hs le_rfl t
    let q := a.labelled x
    let p := q.toCode.compile
    let f := C.labels u le_rfl t
    (p = C.resolve u S ∧ p.length ≤ S * u H ∧
      RunsIn p (3^(treeDepth Q N+1) * u H) ∧ Sends p 0 0 ∧
      ∀ {n : ℕ} {σ V : Type} (D : System n m g N w σ V) {ξ T : ℝ},
        0 ≤ ξ → ξ ≤ 1 / 256 → 0 ≤ T → T ≤ step Q →
        Ready D Q P ξ T (Real.exp (-(Q:ℝ)/4)) C.table →
        ∀ (v : Span V) (h : D.Valid v Q P ξ T) (hfit : v.slots N ≤ S),
        ‖Program.eval p * encode (D.rootInput v u H h.fits hfit) -
          encode (D.rootInput v u H h.fits hfit) * D.target v T‖ ≤
          (u H : ℝ) * (N:ℝ)^2 * Real.exp (-(Q:ℝ)/4)) ∧
    (∀ {β : Type} (consume : β → Tagged (Registers u H S w m g) (u H) → β) (init : β),
      f.run u hS consume (Walk.fuel S (u H)) init = (q.tags.foldl consume init,0) ∧
      q.tags.length ≤ S * u H ∧
      (∀ j, (f.run u hS consume j init).2 < 2^(pcBits u H) ∧
        ((f.run u hS consume j init).2 ≠ 0 ↔ j < x.activeSteps)) ∧
      x.activeSteps ≤ 2*((S+1)*u H)+(C.resolve u S).length ∧
      f.total u hS ≤ (S+1)*LocalLabels.wholeRate leaf u u H) ∧
    (∀ b B rev k, k < 2^b →
      f.relay u hS b B rev k = a.port.ask B rev k ∧
      f.charge u hS b B rev k ≤ LocalLabels.relayPrice leaf u H b (u H)) := by
  let f := C.labels (printBudget leaf) le_rfl t
  exact ⟨f.physical hS hs,fun {_} consume init => f.controller hS hs consume init,
    f.enclosing hS hs⟩

end CoulombDynamics.Partition.Window