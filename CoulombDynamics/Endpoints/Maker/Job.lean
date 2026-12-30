module

public import CoulombDynamics.Endpoints.Maker.Paced
public import CoulombDynamics.Endpoints.Maker.Circuits
public import CoulombDynamics.Endpoints.Maker.Generators

/-!
# Serial programs and their online instruction budgets
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform


open Rotation Rotation.Interpreter Builder

namespace Circuit

variable {n m g C w d L : ℕ} {p : Parameters} {S : (Config n m g → ℂ) → Prop}
    {A : Op n m g} {T ε : ℝ} {r : Overhead} {v : Mode}

/-- One visit per emitted gate. Each visit includes the local lookup,
the clock state used for the next visit and, when called for, both
bounded integer scripts generating its elementary rotation. -/
def Online (x : Circuit S A ε w v p T r L d)
    (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) : Prop :=
  let b := pacedBits r L
  let f := Interpreter.precision (Walk.price r r)
  let port := x.marked.bankPort x.base.walk b
  let pad := silent (Paced.first (g:=g) (W:=Fin w) hi.electrons hi.cutoff) b
  let radix := Walk.radix (counterLimit r L) (r L)
  let t := pacedTape x hi hL
  (∀ s ∈ x.sources,
    Bank.Fits f r L (bits (b+1)) s.2.mass ∧
    Bank.Fits f r L (b+4) (angleScript b s.2.angle s.2.piScale) ∧ Bank.bill b s ≤ Bank.work f r L) ∧
  ∀ {β : Type} (consume : β → Entry (Wires n (RecordWires m g) (Fin w)) b → β) (u : β),
    let next := fun j => Paced.run port radix pad consume j u
    next (Walk.fuel (counterLimit r L) (r L)) = (t.foldl consume u,0) ∧
    (∀ j, (next j).2 ≠ 0 ↔ j < t.length) ∧
    ∀ j, j < t.length → let z := (next j).2
      z < 2^stackPrice r r L ∧ (port.read radix z).access ≤ 3*r L+1 ∧
      t[j]? = some (Paced.item pad (port.read radix z))

theorem online (x : Circuit S A ε w v p T r L d)
    (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) : Online x hi hL :=
  ⟨fun _ hs => Bank.equipment (x.packet_bounds _ hs) (Interpreter.precision (Walk.price r r)),
    fun {_} => paced_control x hi hL⟩

end Circuit

open Circuit

variable {n m g C K w d L : ℕ} {p : Parameters} {S : (Config n m g → ℂ) → Prop}
    {T ε : ℝ} {r : Overhead} {v : Mode}

/-- A single physical implementation, with the very same work wires
and gate instructions used for its error and cost estimates. -/
def Job (S : (Config n m g → ℂ) → Prop) (hi : Instance p n m C T ε)
    (v : Mode) (r : Overhead) (L : ℕ) : Prop :=
  let G := v.scans n * gateBound (Walk.price r r L) n m p T
  ∃ (hL : budgetLog n m T ε ≤ L) (_ : L ≤ budgetLog n m T ε+3)
    (d : ℕ) (x : Circuit S (lab p T) ε (v.storage n * r L) v p T r L d),
    let q := Rotation.run (pacedTape x hi hL)
    Online x hi hL ∧ Delivered S (lab p T) ε G ⌊G⌋₊ q ∧
      ∀ u, Execution.Pointwise (unitError (pacedBits r L)) q u →
        Delivered S (lab p T) ε G ⌊G⌋₊ u

theorem job (hi : Instance p n m C T ε)
    (hL : budgetLog n m T ε ≤ L ∧ L ≤ budgetLog n m T ε+3)
    (x : Circuit S (lab p T) ε w v p T r L d) (hw : w = v.storage n * r L) :
    Job S hi v r L := by
  subst w
  exact ⟨hL.1,hL.2,d,x,online x hi hL.1,paced_sound x hi hL.1⟩

theorem all_job (hi : Instance p n m C T ε) (s : Supply p T)
    (e : ∀ i, DyadicSample i ε) (hk : Stop (fun i => (e i).code) K)
    (f : All g C v r) : Job (Labelled (g:=g)) hi v r (readIndex n m s e K) := by
  let x := f hi s e K hk
  exact job hi (readIndex_spec _ _ hi.time hi.accuracy s e hk) x rfl

theorem low_job (hi : Instance p n m C T ε) (s : Supply p T)
    (e : ∀ i, DyadicSample i ε) (hk : Stop (fun i => (e i).code) K)
    (h : Low S p T ε (r (readIndex n m s e K))) :
    Job S hi .borrowed r (readIndex n m s e K) :=
  job hi (readIndex_spec _ _ hi.time hi.accuracy s e hk)
    (Low.circuit r _ h) (by simp [Mode.storage])

end CoulombDynamics.FinalTime.Maker
