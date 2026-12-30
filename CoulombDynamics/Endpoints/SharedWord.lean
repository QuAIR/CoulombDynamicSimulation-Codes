module

public import CoulombDynamics.Uniform.Reading.Answers
public import CoulombDynamics.Endpoints.Prepared
public import CoulombDynamics.Endpoints.Maker.Arithmetic

/-!
# A single emitted word for every compatible physical instance
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Maker Maker.Circuit Rotation Preparation Builder

open scoped Matrix.Norms.L2Operator

variable {n m g C w L j : ℕ} {p : Parameters} {S : (Config n m g → ℂ) → Prop}
    {T ε : ℝ} {r : Overhead} {v : Mode} {x : Reading}

/-- Transport the certificate, leaving the decoded gates, their order
and all the wires fixed. -/
theorem common_delivery (h : x.Matches n m C L p T ε) (a : ℕ)
    {q : DataProgram n m g w}
    (done : let b := Reading.digits C L
            let G := v.scans n * gateBound a n m (x.model b) (x.time b)
            Delivered S (lab (x.model b) (x.time b)) (Reading.tolerance L) G ⌊G⌋₊ q) :
    let G := v.scans n * gateBound (2*a) n m p T
    Delivered S (lab p T) ε G ⌊G⌋₊ q := by
  let b := Reading.digits C L
  have hc : ‖(lab (x.model b) (x.time b) : Op n m g) - lab p T‖ ≤
      Reading.tolerance L/4 := by rw [norm_sub_rev]; exact h.finalTime
  have he : Reading.tolerance L + Reading.tolerance L/4 ≤ ε := by
    linarith [h.room,Reading.tolerance_pos L]
  have hp := (done.2.2.1.replace hc).weaken he
  have hg := mul_le_mul_of_nonneg_left (h.finalCost a) (Nat.cast_nonneg (v.scans n))
  exact ⟨done.1.trans hg,done.2.1.weaken (Nat.floor_mono hg),hp,hp.certified⟩

/-- Quantifier order matters. The generating circuit and the emitter
are fixed given the integer rows. The physical model, duration, error
and even an independent perturbation of each gate are quantified later. -/
def SharedWord (S : (Config n m g → ℂ) → Prop) (x : Reading) (C L : ℕ)
    (v : Mode) (r : Overhead) (j : ℕ) : Prop :=
  let b := Reading.digits C L
  let u := x.model b
  let t := x.time b
  let w := v.storage n*r j
  let a := reserve (2*C) (Walk.price r r)
  ∃ (hi : Instance u n m (2*C) t (Reading.tolerance L / 2))
    (hj : budgetLog n m t (Reading.tolerance L / 2) ≤ j)
    (d : ℕ) (z : Circuit S (lab u t) (Reading.tolerance L / 2) w v u t r j d),
    let tape := surround (Paced.first hi.electrons hi.cutoff) (slots (2*C) n)
      (pacedTape z hi hj)
    let q := Rotation.run tape
    Online z hi hj ∧ Arithmetic z hi hj ∧
    (∀ y, Meter.Bound (fee r y j) tape.length (fees z hi hj y)) ∧
    (∀ {β : Type} (consume : β → Entry (Wires n (RecordWires m g) (Fin w)) (pacedBits r j) → β)
      (init : β), emitPrepared z hi consume init = tape.foldl consume init) ∧
    ∀ p T ε, x.Matches n m C L p T ε →
      let G := v.scans n * gateBound (2*a j) n m p T
      Delivered S (lab p T) ε G ⌊G⌋₊ q ∧
      ∀ q', Execution.Pointwise (operationError a j) q q' →
        Delivered S (lab p T) ε G ⌊G⌋₊ q'

theorem share (hx : x.Possible n m C L)
    (h : Prepared S hx.instance_time v r j) : SharedWord S x C L v r j := by
  obtain ⟨_,_,_,hi,hj,d,z,h₁,h₂,h₃,_,h₄,h₅⟩ := h
  refine ⟨hi,hj,d,z,h₁,arithmetic z hi hj,h₂,h₃,?_⟩
  intro p T ε hs
  let a := reserve (2*C) (Walk.price r r)
  exact ⟨common_delivery (v:=v) hs (a j) h₄,
    fun _ hq => common_delivery (v:=v) hs (a j) (h₅ _ hq)⟩

end CoulombDynamics.FinalTime
