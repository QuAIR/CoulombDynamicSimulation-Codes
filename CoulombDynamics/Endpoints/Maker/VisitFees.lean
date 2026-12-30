module

public import CoulombDynamics.Endpoints.Maker.Job
public import CoulombDynamics.Uniform.Stream.Allowance
public import CoulombDynamics.Uniform.Stream.VisitCost

/-!
# The dispatch and rendering bill for each final-time gate
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Rotation Rotation.Interpreter Builder Stream.Cursor Preparation

namespace Circuit

variable {n m g C w d L : ℕ} {p : Parameters} {S : (Config n m g → ℂ) → Prop}
    {A : Op n m g} {T ε : ℝ} {r : Overhead} {v : Mode}
    (x : Circuit S A ε w v p T r L d)

def fee (r u : Overhead) := Meter.rate r r (Interpreter.precision (Walk.price r r)) u 0

/-- The accounting trace is a specification. The emitter uses a single
packed cursor, and does not have to allocate the trace. -/
def fees (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) (u : Overhead) :=
  let l := Paced.logEntries x.packets (counter_le (r:=r) (v:=v) hi hL)
  Meter.book (slots C n) (u L+1)
    (l.map fun e => Meter.pay (pacedBits r L) (u L) 0 e.access e.out)

theorem metered (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) (u : Overhead) :
    let i := Paced.first (g:=g) (W:=Fin w) hi.electrons hi.cutoff
    let t := surround i (slots C n) (pacedTape x hi hL)
    Meter.Bound (fee r u L) t.length (fees x hi hL u) := by
  intro i t
  let hv := counter_le (r:=r) (v:=v) hi hL
  let y := x.packets.mono hv (le_refl (r L)) (le_refl (r L))
  let z := (x.tapeWalk (pacedBits r L)).mono hv (le_refl (r L)) (le_refl (r L))
  let f := Interpreter.render (W:=Wires n (RecordWires m g) (Fin w)) (pacedBits r L)
  have hl : y.events.length = (pacedTape x hi hL).length := by
    have he : y.events.map (Dispatch.map f) = z.events := y.erased_events z (f:=f) rfl
    rw [pacedTape,Paced.tape,List.length_map]
    exact (List.length_map (f:=Dispatch.map f) (as:=y.events)).symm.trans (congrArg List.length he)
  unfold t
  rw [Preparation.length]
  refine Meter.book_bound ?_ (Meter.single r r (Interpreter.precision (Walk.price r r)) u 0 L)
    hl _
  intro e he
  have ha : e.access ≤ 3*r L+1 := (y.one_event e he).access.trans (by omega)
  have hs : ∀ s ∈ e.out, Admitted (r L) s := by
    intro s hs
    apply x.packet_bounds
    rw [← y.events_spec.1]
    exact List.mem_filterMap.mpr ⟨e,he,hs⟩
  exact Meter.clocked (v:=r) (r:=r) (L:=L) ha hs (Interpreter.precision (Walk.price r r)) u

end Circuit

end CoulombDynamics.FinalTime.Maker
