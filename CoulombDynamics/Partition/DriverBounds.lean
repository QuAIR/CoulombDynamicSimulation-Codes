module

public import CoulombDynamics.Partition.Driver

/-!
# Inductive gates, memory, streaming and depth bounds for the ragged tree
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution ColorWord Schedule Dispatch.Costs CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

variable {n N Q P S w H m g d warm W : ℕ} {leaf : Overhead} {J σ V : Type}

theorem split_volume {l n c u : ℕ} (h : l+n+3*c ≤ u) (S f i : ℕ) :
    S*l+(S*n+2*(S*c+f*u)+(S*c+i*u)) ≤ (S+2*f+i)*u := by
  calc
    _ = S*(l+n+3*c)+(2*f+i)*u := by ring
    _ ≤ S*u+(2*f+i)*u := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    _ = _ := by ring

theorem split_visits {l n c u : ℕ} (h : l+n+3*c ≤ u) (f i : ℕ) :
    l+(n+2*(c+f*u)+(c+i*u)) ≤ (1+2*f+i)*u := by
  simpa only [one_mul] using split_volume h 1 f i

theorem split_trace {l n c u : ℕ} (h : l+n+3*c+1 ≤ u) (hS : 0 < S) (f i : ℕ) :
    S*l+(S*n+2*(S*c+f*u)+(S*c+i*u))+1 ≤ (S+2*f+i)*u := by
  have hu := split_volume (l := l+1) (n := n) (c := c) (u := u) (by omega) S f i
  rw [Nat.mul_succ] at hu
  omega

theorem split_stack {l n c u : ℕ} (h : l+n+3*c+1 ≤ u) (d : ℕ) :
    max l ((d+1)*u+c+n)+1 ≤ (d+1+1)*u := by
  rw [Nat.succ_mul (d+1)]
  omega

theorem rate_pos (leaf : Overhead) (H : ℕ) : 0 < rate leaf H := by
  change 0 < physical leaf H + (LeafTransfer.traceCost leaf H + tracePrice H +
    3*Dispatch.traceCost H + 1)
  omega

variable (C : Driver leaf N Q P H m g w)

def terminal (C : Driver leaf N Q P H m g w) (d : ℕ) (hS : 0 < S) :
    C.Bounds S d (.terminal S) (Procedure.nil _) where
  fits := Procedure.nil_fits.weaken (Nat.zero_le _) (Nat.zero_le _)
  idle := Procedure.nil_idle
  source _ := Procedure.Sourced.nil _
  trace := ⟨.leaf [],rfl,(Stream.Bound.leaf (p := []) (Nat.zero_le _)).mono
    le_rfl (Nat.zero_le _) (Nat.mul_pos hS (rate_pos leaf H))⟩

variable {F I : Schedule}
  {f : Procedure (Array (nextF Q warm S) w m g)}
  {i : Procedure (Array (nextI Q warm S) w m g)}

def combine (C : Driver leaf N Q P H m g w) (hS : 0 < S) (hs : S ≤ 2*N)
    (x : C.Bounds _ d F f) (y : C.Bounds _ d I i) :
    C.Bounds S (d+1) (.split S F I) (C.pair warm S hS hs f i) := by
  letI : NeZero S := ⟨hS.ne'⟩
  let a := C.room
  have hw := C.small hs
  have hf := nextF_le Q warm S
  have hi := nextI_le Q warm S
  have hp : LeafTransfer.budget leaf H + nodeCost N Q P w + 3*Dispatch.work H ≤ rate leaf H := by
    have he := a.node_price
    change _ ≤ (LeafTransfer.budget leaf H + nodePrice H + 3*Dispatch.work H) + streaming leaf H
    omega
  have ht : LeafTransfer.traceCost leaf H + tracePrice H + 3*Dispatch.traceCost H + 1 ≤
      rate leaf H := Nat.le_add_left ..
  constructor
  · have hu := Dispatch.call_fits a hw.le hf C.modes C.grid x.fits
    have hv := Dispatch.call_fits a hw.le hi C.modes C.grid y.fits
    have hr := nodeStage_fits a.four hu hv
    have hl := LeafTransfer.fits leaf a.four a.Qle a.storage hw hS a.leaves C.modes C.grid
      (Fintype.card_fin _) C.length
    exact (hl.changeEq.serial hr).weaken (split_volume hp S F.volume I.volume)
      (split_visits hp F.visits I.visits)
  · have hu := Dispatch.call_idle N Q P hw.le (hf.trans_lt hw) x.idle
    have hv := Dispatch.call_idle N Q P hw.le (hi.trans_lt hw) y.idle
    exact (LeafTransfer.procedure_idle hw a.leaves (Instances.sends C.silent)).changeEq.serial (nodeStage_idle a.four hu hv)
  · intro hq
    have hu := Dispatch.call_sourced N Q P hw.le (x.source hq)
    have hv := Dispatch.call_sourced N Q P hw.le (y.source hq)
    exact (LeafTransfer.procedure_sourced hq S).serial (nodeStage_sourced a.four hu hv)
  let u := Dispatch.callVisit a hw.le hf C.modes C.grid x.trace
  let v := Dispatch.callVisit a hw.le hi C.modes C.grid y.trace
  let l := LeafTransfer.visit a leaf C.length hw hS C.modes C.grid
  exact (l.serial (nodeVisit a hS u v)).lift
    (split_stack ht d)
    (split_trace ht hS F.volume I.volume)

def bounds (C : Driver leaf N Q P H m g w) :
    ∀ d warm S (hS : 0 < S) (hs : S ≤ 2*N),
      C.Bounds S d (Schedule.build Q d warm S) (C.build d warm S hS hs)
  | 0, _, _, hS, _ => C.terminal 0 hS
  | d+1, warm, S, hS, hs => by
    rw [Schedule.build,build]
    split
    · exact C.terminal (d+1) hS
    exact C.combine hS hs
      (C.bounds d (warm-1) _ (nextF_pos C.order_pos warm hS) ((nextF_le _ _ _).trans hs))
      (C.bounds d (warm-1) _ (nextI_pos C.order_pos warm hS) ((nextI_le _ _ _).trans hs))

end CoulombDynamics.Partition.Window.Driver
