module

public import CoulombDynamics.Endpoints.Maker.Dispatch

/-!
# Stopping a final-time job using only a finite counter
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform


open Rotation Rotation.Interpreter Builder

namespace Circuit

variable {n m g C w d L : ℕ} {p : Parameters} {S : (Config n m g → ℂ) → Prop}
    {A : Op n m g} {T ε : ℝ} {r : Overhead} {v : Mode}
    (x : Circuit S A ε w v p T r L d)

/-- This upper limit, including its bit length, depends only on integers
already available before the first emitted gate. -/
def counterLimit (r : Overhead) (L : ℕ) := 2^(gateExponent r L+2)-1

theorem counter_bits (r : Overhead) (L : ℕ) :
    counterLimit r L + 1 = 2^(gateExponent r L+2) :=
  Nat.sub_add_cancel (Nat.two_pow_pos _)

theorem counter_le (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    volume n (v.scans n * gateBound (r L) n m p T) ≤ counterLimit r L :=
  Nat.le_sub_of_add_le (volume_bits (electron_bits hi r hL) (gate_exponent hi r hL v))

theorem integer_stack (r : Overhead) (h : 1 ≤ L) :
    Walk.cursorBits (counterLimit r L) (r L) (r L) ≤ stackPrice r r L := by
  rw [Walk.cursorBits,stackPrice_eq]
  exact Nat.mul_le_mul_right _ (Walk.digitBits_le (counter_bits r L).le ((r+4).bits L h))

/-- The counter reserves enough bits for every admissible job. Its maximum
value is not the number of calls. The terminal state is absorbing. -/
theorem integer_control (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L)
    (b : ℕ) {β : Type} (consume : β → Entry (Wires n (RecordWires m g) (Fin w)) b → β)
    (u : β) :
    let l := counterLimit r L
    let port := x.marked.bankPort x.base.walk b
    let advance := fun j => port.run (Walk.radix l (r L)) consume j u
    advance (Walk.fuel l (r L)) = ((x.tape b).foldl consume u,0) ∧
    (∀ j, (advance j).2 ≠ 0 ↔ j < (x.tapeWalk b).activeSteps) ∧
    (∀ j, (advance j).2 < 2^stackPrice r r L) ∧
    ∀ B rev j, Stream.Cursor.Within (r L) (r L) (port.ask B rev j) := by
  let y := (x.tapeWalk b).mono (counter_le (v:=v) (r:=r) hi hL) le_rfl le_rfl
  obtain ⟨he,_,hs,hb,hp⟩ := Stream.Port.controller y
    (x.marked.bankPort x.base.walk b) consume u
  have h : 1 ≤ L := (by have := budgetLog_min n m T ε; omega)
  exact ⟨he,hs,fun j => (hb j).trans_le
    (Nat.pow_le_pow_right (by decide) (integer_stack r h)),hp⟩

def integerWork (r : Overhead) : Overhead := expense r * (3*r+2)

/-- The charge counts each active dispatch, including those with no output,
its local accesses, and the full rotation program at each emitted gate. -/
theorem integer_work (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    let b := operationBits r L+1
    let y := (x.tapeWalk b).mono (counter_le (v:=v) (r:=r) hi hL) le_rfl le_rfl
    y.events.length = (x.tapeWalk b).activeSteps ∧
    y.events.filterMap Stream.Cursor.Dispatch.out = x.tape b ∧
    (↑(y.events.length + (y.events.map Stream.Cursor.Dispatch.access).sum +
      (x.sources.map (Bank.bill b)).sum) : ℝ) ≤
      v.scans n * gateBound (integerWork r L) n m p T := by
  intro b y
  let z := x.tapeWalk b
  refine ⟨y.events_spec.2,y.events_spec.1,?_⟩
  have h : y.events.length = z.events.length :=
    y.events_spec.2.trans z.events_spec.2.symm
  have ht : y.events.length ≤ z.load := by rw [h,Walk.load]; omega
  have hp := Stream.Cursor.access_le y.events y.one_event
  let B := (x.sources.map (Bank.bill b)).sum
  have ha : y.events.length + (y.events.map Stream.Cursor.Dispatch.access).sum + B ≤
      (z.load + B) * (3*r L+2) := by
    apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left hp _) _)
    nlinarith [Nat.mul_le_mul_right (3*r L) ht]
  refine (show _ ≤ (↑((z.load+B)*(3*r L+2)):ℝ) by exact_mod_cast ha).trans ?_
  rw [Nat.cast_mul,Nat.cast_add]
  refine (mul_le_mul_of_nonneg_right (charged x hi hL) (Nat.cast_nonneg _)).trans_eq ?_
  rw [integerWork,Overhead.times_eval]
  change _ = _ * gateBound (expense r L * (3*r L+2)) n m p T
  unfold gateBound
  push_cast
  ring

end Circuit

end CoulombDynamics.FinalTime.Maker
