module

public import CoulombDynamics.Partition.TreePrint
public import CoulombDynamics.Uniform.Coefficients.Printable

/-!
# Uniform pulse width for all levels of the ragged tree

The activity wire controls the local preparation and reflection once.
A child receives its activity as data and is never placed under an
additional layer of controls.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord ControlWord Schedule Dispatch.Costs
open scoped Classical

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

variable {N Q P S w H m g d warm z : ℕ} {leaf : Overhead}

theorem wake_printable (N P S w m g : ℕ) (hQ : 4 ≤ Q) (b : Bool) :
    Program.Printable (SignalPlan.innerWidth Q+1) (wake N P S w m g hQ b) :=
  Bank.across_printable _ _
    ((SignalPlan.inner_start_printable hQ Empty (SeedWires N Q P) b).control 1).compile

theorem pulse_printable (N P S w m g : ℕ) (hQ : 4 ≤ Q) (b c : Bool) :
    Program.Printable (SignalPlan.innerWidth Q+1) (pulse N P S w m g hQ b c) :=
  Bank.across_printable _ _
    ((SignalPlan.inner_reflect_printable hQ Empty (SeedWires N Q P) b c).control 1).compile

theorem nodeStage_printable (hQ : 4 ≤ Q) (hz : SignalPlan.innerWidth Q + 1 ≤ z)
    {p q : Procedure (Register N Q P S w m g)} (hp : p.Printable z) (hq : q.Printable z) :
    (nodeStage hQ p q).Printable z := by
  have hu : (Head.openAll N Q P S w m g).Printable z :=
    Procedure.Printable.readInto _ _ (by omega)
  have hv : (rounds hQ p q).Printable z := Procedure.Printable.recovery
    ((wake_printable _ _ _ _ _ _ hQ false).mono hz)
    ((pulse_printable _ _ _ _ _ _ hQ true false).mono hz)
    ((pulse_printable _ _ _ _ _ _ hQ false true).mono hz)
    ((wake_printable _ _ _ _ _ _ hQ true).mono hz) hp hq
  exact (hu.bracket hv).allocate

namespace Driver

variable (C : Driver leaf N Q P H m g w)

theorem pair_printable (hz : SignalPlan.innerWidth Q + 1 ≤ z) (ht : 2 ≤ z)
    (ha : Program.Printable z C.table) (hS : 0 < S) (hs : S ≤ 2*N)
    {f : Procedure (Array (nextF Q warm S) w m g)}
    {i : Procedure (Array (nextI Q warm S) w m g)}
    (hf : f.Printable z) (hi : i.Printable z) : (C.pair warm S hS hs f i).Printable z := by
  let _ : NeZero S := ⟨hS.ne'⟩
  have hu := Dispatch.call_printable N Q P (C.small hs).le ht hf
  have hv := Dispatch.call_printable N Q P (C.small hs).le ht hi
  exact (LeafTransfer.procedure_printable ha ht S).serial (nodeStage_printable C.room.four hz hu hv)

theorem build_printable (hz : SignalPlan.innerWidth Q + 1 ≤ z) (ht : 2 ≤ z)
    (ha : Program.Printable z C.table) (d warm S : ℕ) (hS : 0 < S) (hs : S ≤ 2*N) :
    (C.build d warm S hS hs).Printable z := by
  induction d generalizing warm S with
  | zero => exact Procedure.Printable.nil _
  | succ d ih =>
    rw [build]
    split
    · exact Procedure.Printable.nil _
    exact C.pair_printable hz ht ha hS hs
      (ih (warm-1) _ (nextF_pos C.order_pos warm hS) ((nextF_le Q warm S).trans hs))
      (ih (warm-1) _ (nextI_pos C.order_pos warm hS) ((nextI_le Q warm S).trans hs))

end Driver

end CoulombDynamics.Partition.Window
