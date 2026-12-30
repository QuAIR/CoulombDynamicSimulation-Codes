module

public import CoulombDynamics.Partition.MarkedExternal

/-!
# Physical and numerical guarantees of the same source-code reader

The specification decodes the integer-labelled source into a native
program and tests that program against every admissible active window.
The printer itself takes an arbitrary receiver, so the decoded list
used in the proof need not be stored.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver.LocalLabels

open Execution Macro ColorWord CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

variable {N Q P H m g w S : ℕ} {leaf : Overhead} {β : Type}
    {C : Driver leaf N Q P H m g w} (a : C.LocalLabels (printBudget leaf H))
    (hS : 0 < S) (hs : S ≤ 2*N)

/-- The width is the same for the analytic program and the integer-labelled source. -/
def native : Program.Labelled (printBudget leaf H) (C.resolve (printBudget leaf) S) :=
  a.source (printBudget leaf) hS hs (budget_le_printBudget leaf H)

theorem physical :
    let u := printBudget leaf
    let p := (a.native hS hs).toCode.compile
    p = C.resolve u S ∧
    p.length ≤ S * u H ∧
    RunsIn p (3^(treeDepth Q N+1) * u H) ∧ Sends p 0 0 ∧
    ∀ {n : ℕ} {σ V : Type} (D : System n m g N w σ V) {ξ T : ℝ},
      0 ≤ ξ → ξ ≤ 1 / 256 → 0 ≤ T → T ≤ step Q →
      Ready D Q P ξ T (Real.exp (-(Q:ℝ)/4)) C.table →
      ∀ (x : Span V) (h : D.Valid x Q P ξ T) (hfit : x.slots N ≤ S),
      ‖Program.eval p * encode (D.rootInput x u H h.fits hfit) -
        encode (D.rootInput x u H h.fits hfit) * D.target x T‖ ≤
        (u H : ℝ) * (N:ℝ)^2 * Real.exp (-(Q:ℝ)/4) := by
  dsimp only
  rw [(a.native hS hs).compile_source]
  exact ⟨rfl,(addressed leaf C hS hs).2.2.2⟩

set_option synthInstance.maxSize 8192

theorem controller
    (consume : β → Tagged (Registers (printBudget leaf) H S w m g) (printBudget leaf H) → β)
    (init : β) :
    let u := printBudget leaf
    let x := C.walk u hS hs (budget_le_printBudget leaf H)
    a.run u hS consume (Walk.fuel S (u H)) init =
      ((a.native hS hs).tags.foldl consume init,0) ∧
    (a.native hS hs).tags.length ≤ S * u H ∧
    (∀ j, (a.run u hS consume j init).2 < 2^(pcBits u H) ∧
      ((a.run u hS consume j init).2 ≠ 0 ↔ j < x.activeSteps)) ∧
    x.activeSteps ≤ 2*((S+1)*u H)+(C.resolve u S).length ∧
    a.total u hS ≤ (S+1)*wholeRate leaf u u H := by
  let u := printBudget leaf
  have hv := budget_le_printBudget leaf H
  refine ⟨a.run_source u hS hs hv consume init,?_,?_,
    (C.walk u hS hs hv).activeSteps_le,a.total_le u hS hs hv u le_rfl⟩
  · rw [Program.Labelled.length]
    exact (addressed leaf C hS hs).2.2.2.1
  intro j
  obtain ⟨hk,he⟩ := a.progress u hS hs hv consume j init
  exact ⟨hk.trans_le (Nat.pow_le_pow_right (by decide) (C.pc_bound u hs)),he⟩

theorem enclosing (b B : ℕ) (rev : Bool) (k : ℕ) (hk : k < 2^b) :
    let u := printBudget leaf
    let t := a.paired u hS hs (budget_le_printBudget leaf H)
    a.relay u hS b B rev k = t.port.ask B rev k ∧
    a.charge u hS b B rev k ≤ relayPrice leaf u H b (u H) :=
  ⟨a.relay_eq _ hS hs (budget_le_printBudget leaf H) B rev hk,
    a.charge_le _ hS hs (budget_le_printBudget leaf H) B rev hk⟩

end CoulombDynamics.Partition.Window.Driver.LocalLabels