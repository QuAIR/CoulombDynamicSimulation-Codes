module

public import CoulombDynamics.Endpoints.Maker.VisitFees

/-!
# A serial final-time emitter with slots for input setup and restoration
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Rotation Preparation Circuit Builder
open Workspace.Borrow.Listing.InPlace

variable {n m g C w d L : ℕ} {p : Parameters} {S : (Config n m g → ℂ) → Prop}
    {A : Op n m g} {T ε : ℝ} {r : Overhead} {v : Mode}

namespace Circuit

/-- Send the header and trailer without constructing a list of blank
instructions. The middle term is the same cursor as for the unwrapped
serial implementation. -/
def emitPrepared (x : Circuit S A ε w v p T r L d)
    (hi : Instance p n m C T ε)
    {β : Type} (consume : β → Entry (Wires n (RecordWires m g) (Fin w)) (pacedBits r L) → β)
    (u : β) : β :=
  let b := pacedBits r L
  let i := Paced.first (g:=g) (W:=Fin w) hi.electrons hi.cutoff
  let port := x.marked.bankPort x.base.walk b
  let radix := Walk.radix (counterLimit r L) (r L)
  let v₀ := spend i consume (slots C n) u
  let v₁ := Paced.run port radix (silent i b) consume (Walk.fuel (counterLimit r L) (r L)) v₀
  spend i consume (slots C n) v₁.1

theorem emitPrepared_eq (x : Circuit S A ε w v p T r L d)
    (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L)
    {β : Type} (consume : β → Entry (Wires n (RecordWires m g) (Fin w)) (pacedBits r L) → β)
    (u : β) :
    emitPrepared x hi consume u =
      (surround (Paced.first hi.electrons hi.cutoff) (slots C n)
        (pacedTape x hi hL)).foldl consume u := by
  let b := pacedBits r L
  let i := Paced.first (g:=g) (W:=Fin w) hi.electrons hi.cutoff
  let port := x.marked.bankPort x.base.walk b
  let B := Walk.radix (counterLimit r L) (r L)
  let f := fun z => (Paced.run port B (silent i b) consume
    (Walk.fuel (counterLimit r L) (r L)) z).1
  exact serve (f:=f) i consume (fun z => congrArg Prod.fst
    (paced_control x hi hL consume z).1) _ _

end Circuit

/-- All work before and after traversal has actual time slots, even
for a core with no gates. Lookup costs during traversal are additional. -/
def Prepared (S : (Config n m g → ℂ) → Prop) (hi : Instance p n m C T ε)
    (v : Mode) (r : Overhead) (L : ℕ) : Prop :=
  let a := reserve C (Walk.price r r)
  let G := v.scans n * gateBound (a L) n m p T
  let w := v.storage n * r L
  budgetLog n m T ε ≤ L ∧ L ≤ budgetLog n m T ε+4 ∧
  slots C n < 2^(directoryFactor C+L) ∧
  ∃ (hi' : Instance p n m C T (ε/2)) (hL : budgetLog n m T (ε/2) ≤ L)
    (d : ℕ) (x : Circuit S (lab p T) (ε/2) w v p T r L d),
    let t := surround (Paced.first hi.electrons hi.cutoff) (slots C n) (pacedTape x hi' hL)
    let y := Rotation.run t
    Online x hi' hL ∧
    (∀ u, Meter.Bound (fee r u L) t.length (fees x hi' hL u)) ∧
    (∀ {β : Type} (consume : β → Entry (Wires n (RecordWires m g) (Fin w)) (pacedBits r L) → β)
      (u : β), emitPrepared x hi' consume u = t.foldl consume u) ∧
    y.length = slots C n + (pacedTape x hi' hL).length + slots C n ∧
    Delivered S (lab p T) ε G ⌊G⌋₊ y ∧
    ∀ z, Execution.Pointwise (operationError a L) y z → Delivered S (lab p T) ε G ⌊G⌋₊ z

theorem Job.prepare (hi : Instance p n m C T ε)
    {hi' : Instance p n m C T (ε/2)} (h : Job S hi' v r L) : Prepared S hi v r L := by
  let a := reserve C (Walk.price r r)
  let G := v.scans n * gateBound (a L) n m p T
  let w := v.storage n * r L
  obtain ⟨hL,hu,d,x,hx,hy,_⟩ := h
  obtain ⟨_,h₁,h₂⟩ := half_bounds hi
  have hl := h₁.trans hL
  have hn := hi.scale.1.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl)
  have hc := hi.accuracy
  let i := Paced.first (g:=g) (W:=Fin w) hi.electrons hi.cutoff
  let t := pacedTape x hi' hL
  let y := Rotation.run (surround i (slots C n) t)
  have hs : y.length = slots C n + t.length + slots C n := by
    unfold y
    rw [run_length,Preparation.length]
  have hg : (y.length:ℝ) ≤ G := by
    rw [hs,Nat.cast_add,Nat.cast_add,← run_length t]
    exact (add_le_add_left (add_le_add_right hy.1 _) _).trans
      (final_bound C (Walk.price r r) v hi.electrons hi.time)
  have hy' : Clean (legal n m g (Fin w)) S y (lab p T) (ε/2) :=
    Paced.transport hy.2.2.1 (surround_eval i (slots C n) t)
  have hd := (RunsIn.sequential y).weaken (Nat.le_floor hg)
  refine ⟨hl,by omega,slots_fit C hn,hi',hL,d,x,hx,metered x hi' hL,?_,hs,
    ⟨hg,hd,hy'.weaken (by linarith),(hy'.weaken (by linarith : ε/2 ≤ ε)).certified⟩,?_⟩
  · exact fun {_} f z => emitPrepared_eq x hi' hL f z
  exact fun _ hz => deliver hi hl (gate_exponent hi a hl v) (hy'.weaken (by linarith)) hg hd hz

end CoulombDynamics.FinalTime.Maker
