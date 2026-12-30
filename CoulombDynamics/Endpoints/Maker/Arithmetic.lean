module

public import CoulombDynamics.Endpoints.Maker.VisitFees
public import CoulombDynamics.Uniform.Stream.Locate

/-!
# The actual serial rendering port with bounded cursor arithmetic
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker.Circuit

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Rotation Rotation.Interpreter Builder CoulombDynamics.Uniform.Stream CoulombDynamics.Uniform.Stream.Cursor

variable {n m g C w d L : ℕ} {p : Parameters} {S : (Config n m g → ℂ) → Prop}
    {A : Op n m g} {T ε : ℝ} {r : Overhead} {v : Mode}
    (x : Circuit S A ε w v p T r L d)

/-- The report at each visited cursor gives the exact entry read by
the emitting port. A fixed charge per access covers all traversal
arithmetic in addition to the rendering scripts. -/
def Arithmetic (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) : Prop :=
  let hv := counter_le (r:=r) (v:=v) hi hL
  let B := Walk.radix (counterLimit r L) (r L)
  let u := stackPrice r r L
  let b := pacedBits r L
  let f := Machine.factor Navigation.program
  ∀ e ∈ Paced.logEntries x.packets hv,
    ∃ z, z < 2^u ∧
      let y := Navigation.visit (3*u) B x.packets.code z
      y.event = e ∧
      (x.marked.bankPort x.base.walk b).read B z = y.event.map (Bank.render (r L) b) ∧
      Navigation.steps y + e.access + Meter.renderCost b e.out + 0 ≤ Meter.pay b f 0 e.access e.out ∧
      Navigation.scratch (3*u) y ≤ (r L+1+1)*(f*(3*u+1))

theorem arithmetic (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    Arithmetic x hi hL := by
  unfold Arithmetic
  intro hv B u b f e he
  let p' := x.packets.mono hv (le_refl (r L)) (le_refl (r L))
  have hu := integer_stack r (show 1 ≤ L by have := budgetLog_min n m T ε; omega)
  have hbound : ∀ j, (x.packetPort.relay B (fun _ _ => ()) j ()).2 < 2^u :=
    fun j => (Port.relay_bits p' x.packetPort (fun _ _ => ()) () j).trans_le
      (Nat.pow_le_pow_right (by decide) hu)
  obtain ⟨z,hz,hd⟩ := Navigation.event_witness x.packetPort hbound he
  have ho := Navigation.access x.packets x.packetPort _ hu false hz
  have h' : x.packetPort.ask B false z = e :=
    (x.packetPort.correct B false z).trans hd
  refine ⟨z,hz,?_⟩
  intro y
  have ha : Navigation.Covers (r L+1) (3*u) y e := by rw [← h']; exact ho
  refine ⟨ha.1,?_,Navigation.bill ha e.out,ha.2.2⟩
  exact congrArg (Dispatch.map (Bank.render (r L) b)) (h'.trans ha.1.symm)

end CoulombDynamics.FinalTime.Maker.Circuit
