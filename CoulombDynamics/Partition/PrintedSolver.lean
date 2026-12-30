module

public import CoulombDynamics.Partition.Printed
public import CoulombDynamics.Partition.DriverEnlarge
public import CoulombDynamics.Partition.DriverPrint

/-!
# The physical partition tree with bounded source descriptions
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord Schedule Dispatch.Costs CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

namespace Driver

variable {N Q P S w H m g : ℕ} {leaf : Overhead}

def printBudget (leaf : Overhead) : Overhead :=
  budget leaf + leaf + SignalPlan.innerWidth + 2

theorem budget_le_printBudget (leaf : Overhead) (H : ℕ) : budget leaf H ≤ printBudget leaf H := by
  change budget leaf H ≤ budget leaf H + leaf H + SignalPlan.innerWidth H + 2
  omega

theorem enlarged_printable (C : Driver leaf N Q P H m g w)
    (hS : 0 < S) (hs : S ≤ 2*N) (hq : Program.Printable (leaf H) C.table) :
    Program.Printable (printBudget leaf H) (C.enlarged hS hs (budget_le_printBudget leaf H)) := by
  have he : SignalPlan.innerWidth Q ≤ SignalPlan.innerWidth H :=
    SignalPlan.innerWidth.monotone C.room.Qle
  have ht : SignalPlan.innerWidth Q+1 ≤ printBudget leaf H ∧ 2 ≤ printBudget leaf H ∧
      leaf H ≤ printBudget leaf H := by
    rw [show printBudget leaf H = budget leaf H + leaf H + SignalPlan.innerWidth H + 2 from rfl]
    omega
  exact Program.Printable.onWires
    (C.build_printable ht.1 ht.2.1 (hq.mono ht.2.2) (treeDepth Q N) 3 S hS hs) _

theorem printed (leaf : Overhead) : Printed leaf (printBudget leaf) := by
  intro N Q P H m g w S hQ hw hw' hN hN' hS hs hm hg hP hP' q hq h₀
  have hk : 2*N < 2^w := hN'.trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (show Q < w from hw))
  let a : Room N Q P w H := ⟨⟨hQ,by omega,hN,hk⟩,hN',hP',hw'⟩
  let C : Driver leaf N Q P H m g w := ⟨a,hm,hg,hP,q,hq,Instances.sends h₀⟩
  have hv := budget_le_printBudget leaf H
  refine ⟨C.enlarged hS hs hv,C.enlarged_sourced hS hs hv,C.enlarged_printable hS hs,
    ⟨C.enlarged_walk hS hs hv⟩,C.enlarged_length hS hs hv,
    Instances.runs (C.enlarged_depth hS hs hv),Instances.sends (C.enlarged_idle hS hs hv),?_⟩
  intro n σ V D ξ T hξ hξ' hT ht hready p hp hfit
  have e : C.Conditions D ξ T := ⟨hξ,hξ',hT,ht,hready⟩
  exact Instances.error (e.enlarged_output hS hs hv p hp hfit)

end Driver

/-- A single list implements every valid layout and admits a bounded description
for each native instruction whenever the caller supplies a printable leaf. -/
theorem printed_solver (leaf : Overhead) : ∃ u, Printed leaf u :=
  ⟨Driver.printBudget leaf,Driver.printed leaf⟩

end CoulombDynamics.Partition.Window
