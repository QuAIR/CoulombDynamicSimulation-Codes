module

public import CoulombDynamics.Partition.Addressed
public import CoulombDynamics.Partition.PrintedSolver

/-!
# The addressed partition solver

The same program computed by the numerical cursor is certified for every
valid arrangement of active windows and generators.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord Schedule Dispatch.Costs CoulombDynamics.Uniform
open scoped Matrix.Norms.L2Operator Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

namespace Driver

variable {N Q P H m g w S : ℕ} {leaf u : Overhead}

theorem addressed (leaf : Overhead) : Addressed leaf (printBudget leaf) := by
  intro N Q P H m g w S C hS hs
  have hv := budget_le_printBudget leaf H
  obtain ⟨⟨j,hj⟩,hw⟩ := C.resolve_physical (printBudget leaf) hS hs hv
  have hv' := C.top hS hs
  have hc := (C.top_volume S).trans (Nat.mul_le_mul_left S hv)
  refine ⟨?_,?_,hw,?_,?_,?_,?_⟩
  · intro hq
    rw [hj]
    exact Program.Sourced.onWires (hv'.source hq) _
  · intro hq
    rw [hj]
    have he : SignalPlan.innerWidth Q ≤ SignalPlan.innerWidth H :=
      SignalPlan.innerWidth.monotone C.room.Qle
    have ht : SignalPlan.innerWidth Q+1 ≤ printBudget leaf H ∧ 2 ≤ printBudget leaf H ∧
        leaf H ≤ printBudget leaf H := by
      rw [show printBudget leaf H = budget leaf H + leaf H + SignalPlan.innerWidth H + 2 from rfl]
      omega
    exact Program.Printable.onWires
      (C.build_printable ht.1 ht.2.1 (hq.mono ht.2.2) (treeDepth Q N) 3 S hS hs) _
  · rw [hj,Program.length_onWires]
    exact hv'.fits.length.trans hc
  · rw [hj]
    exact Instances.runs (mapped_depth hv'.fits j
      ((C.top_depth S).trans (Nat.mul_le_mul_left _ hv)))
  · rw [hj]
    exact Instances.sends (hv'.idle.onWires j)
  intro n σ V D ξ T hξ hξ' hT ht hready p hp hfit
  rw [hj]
  have e : C.Conditions D ξ T := ⟨hξ,hξ',hT,ht,hready⟩
  have ht : Solves D Q P S ξ T (C.bank hS hs) (error N Q (layout Q N S)) :=
    e.acts (Geometry.window C.order_pos hs) hS hs
  have hu : (C.bank hS hs).Acts (D.encodeAt p hp.fits hfit) (D.target p T)
      (error N Q (layout Q N S)) := Solves.one D p hp hfit ht
  have hb : error N Q (layout Q N S) ≤
      (printBudget leaf H : ℝ)*(N : ℝ)^2*Real.exp (-(Q:ℝ)/4) :=
    (C.error_bound S).trans (by gcongr)
  exact Instances.error (reservation hu j hb)

end Driver

theorem addressed_solver (leaf : Overhead) : ∃ u, Addressed leaf u :=
  ⟨Driver.printBudget leaf,Driver.addressed leaf⟩

end CoulombDynamics.Partition.Window
