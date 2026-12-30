module

public import CoulombDynamics.Partition.DriverMeaning

/-!
# The streamed driver realizes the ordered evolution on every bank
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution ColorWord Schedule Dispatch.Costs CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

variable {n N Q P S w H m g d warm W : ℕ} {leaf : Overhead} {J σ V : Type}

variable {D : System n m g N w σ V} {ξ T : ℝ}

/-- The same table is used at each recursive node. -/
structure Conditions (C : Driver leaf N Q P H m g w) (D : System n m g N w σ V)
    (ξ T : ℝ) : Prop where
  low : 0 ≤ ξ
  high : ξ ≤ 1/256
  start : 0 ≤ T
  stop : T ≤ step Q
  ready : Ready D Q P ξ T (Real.exp (-(Q:ℝ)/4)) C.table

variable {C : Driver leaf N Q P H m g w}
  {f : Procedure (Array (nextF Q warm S) w m g)}
  {i : Procedure (Array (nextI Q warm S) w m g)}
  {F I : Schedule}

theorem Conditions.pair (e : C.Conditions D ξ T)
    (hS : 0 < S) (hs : S ≤ 2*N) (h : Geometry Q N (d+1) warm S W)
    (hcut : ¬(warm = 0 ∧ S < Q^3))
    (hf : Solves D Q P (W/(32*Q)) ξ T f (error N Q F))
    (hi : Solves D Q P (W/(32*Q)) ξ T i (error N Q I)) :
    Solves D Q P W ξ T (C.pair warm S hS hs f i) (error N Q (.split S F I)) := by
  let _ : NeZero S := ⟨hS.ne'⟩
  let _ : NeZero Q := ⟨C.order_pos.ne'⟩
  intro J inst A ha
  let a := C.room
  have hw := C.small hs
  have h₁ := Dispatch.call_acts a.toWidths hw ((nextF_le Q warm S).trans_lt hw)
    e.low ha (hf.child a.four e.low ha)
  have h₂ := Dispatch.call_acts a.toWidths hw ((nextI_le Q warm S).trans_lt hw)
    e.low ha (hi.child a.four e.low ha)
  have hg := ha.nodeStage a.four h hcut a.Qlo a.records C.positive a.capacity
    a.leaves e.low e.high e.start e.stop h₁ h₂
  have hl := LeafTransfer.procedure_acts A D hs a.capacity a.leaves ha e.ready
    (Real.exp_pos _).le
  rw [A.target_eq D Q]
  exact (hl.changeEq.serial hg (A.smallTarget_unitary D Q T)).weaken (error_step hs F I)

theorem Conditions.acts (e : C.Conditions D ξ T) (h : Geometry Q N d warm S W)
    (hS : 0 < S) (hs : S ≤ 2*N) :
    Solves D Q P W ξ T (C.build d warm S hS hs) (error N Q (Schedule.build Q d warm S)) := by
  induction d generalizing warm S W with
  | zero => exact terminal_meaning h rfl (error_nonneg _ _ _)
  | succ d ih =>
    rw [build]
    by_cases ht : warm = 0 ∧ S < Q^3
    · rw [ite_eq_left ht]
      exact terminal_meaning h (by rw [Schedule.build,ite_eq_left ht]) (error_nonneg _ _ _)
    rw [ite_eq_right ht,Schedule.build,ite_eq_right ht]
    obtain ⟨hf,hi⟩ := h.descendants C.order_pos
    exact e.pair hS hs h ht
      (ih hf (nextF_pos C.order_pos warm hS) ((nextF_le _ _ _).trans hs))
      (ih hi (nextI_pos C.order_pos warm hS) ((nextI_le _ _ _).trans hs))

end CoulombDynamics.Partition.Window.Driver
