module

public import CoulombDynamics.Endpoints.Maker.Metered
public import CoulombDynamics.Uniform.Stream.PacedGates

/-!
# One finite gate per controller step for the serial implementation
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

/-- The simulation tolerance covers every extra identity pulse, including
an independent error at each occurrence. -/
def pacedBits (r : Overhead) (L : ℕ) := operationBits (Walk.price r r) L+1

def pacedTape (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :=
  let b := pacedBits r L
  let i := Paced.first (g:=g) (W:=Fin w) hi.electrons hi.cutoff
  Paced.tape (x.tapeWalk b) (counter_le (r:=r) (v:=v) hi hL) (silent i b)

theorem paced_length (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    ((pacedTape x hi hL).length:ℝ) ≤
      v.scans n * gateBound (Walk.price r r L) n m p T := by
  have ht := (x.tape_account (pacedBits r L) (account x hi hL)).combined
  refine le_trans ?_ ht
  exact_mod_cast Paced.length_load (counter_le (r:=r) (v:=v) hi hL)
    (x.tapeWalk (pacedBits r L)) (silent (Paced.first hi.electrons hi.cutoff) (pacedBits r L))

theorem paced_sound (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    let b := pacedBits r L
    let G := v.scans n * gateBound (Walk.price r r L) n m p T
    let q := Rotation.run (pacedTape x hi hL)
    Delivered S A ε G ⌊G⌋₊ q ∧
      ∀ u, Execution.Pointwise (unitError b) q u → Delivered S A ε G ⌊G⌋₊ u := by
  let i := Paced.first (g:=g) (W:=Fin w) hi.electrons hi.cutoff
  let b := pacedBits r L
  have hv := counter_le (v:=v) (r:=r) hi hL
  obtain ⟨q,hq,hp⟩ := Paced.pointwise (x.tapeWalk b) hv i
    (unitError_pos b).le (x.tape_physical b)
  have hl : (q.length:ℝ) ≤ v.scans n * gateBound (Walk.price r r L) n m p T := by
    rw [← hp.length,Paced.gates]
    simpa only [pacedTape,Paced.length,b] using paced_length x hi hL
  have h₂ : unitError b + unitError b ≤ operationError (Walk.price r r) L := by
    rw [unitError,operationError]
    unfold b pacedBits
    rw [pow_succ]
    field_simp
    linarith
  have h₁ := (le_add_of_nonneg_right (unitError_pos _).le).trans h₂
  have hd := fun {q' : DataProgram n m g w} => deliver (q':=q') hi hL
    (gate_exponent hi (Walk.price r r) hL v) (Paced.transport x.base.clean hq)
    hl ((RunsIn.sequential _).weaken (Nat.le_floor hl))
  exact ⟨hd (hp.mono h₁),fun _ hu => hd ((hp.trans hu).mono h₂)⟩

/-- Before the j-th gate, the live cursor determines a single bounded
lookup and a single finite instruction. The bound holds also when the
lookup returns no computational gate. -/
theorem paced_control (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L)
    {β : Type} (consume : β → Entry (Wires n (RecordWires m g) (Fin w)) (pacedBits r L) → β)
    (u : β) :
    let b := pacedBits r L
    let port := x.marked.bankPort x.base.walk b
    let pad := silent (Paced.first (g:=g) (W:=Fin w) hi.electrons hi.cutoff) b
    let radix := Walk.radix (counterLimit r L) (r L)
    let next := fun j => Paced.run port radix pad consume j u
    let t := pacedTape x hi hL
    next (Walk.fuel (counterLimit r L) (r L)) = (t.foldl consume u,0) ∧
    (∀ j, (next j).2 ≠ 0 ↔ j < t.length) ∧
    ∀ j, j < t.length → let z := (next j).2
      z < 2^stackPrice r r L ∧ (port.read radix z).access ≤ 3*r L+1 ∧
      t[j]? = some (Paced.item pad (port.read radix z)) := by
  intro b port pad radix next t
  have hv := counter_le (v:=v) (r:=r) hi hL
  let y := x.tapeWalk b
  have hl : t.length = y.activeSteps := Paced.length y hv pad
  refine ⟨Paced.completed y hv port pad consume u,fun j => ?_,?_⟩
  · rw [hl]
    exact Paced.active y hv port pad consume u j
  intro j hj
  rw [hl] at hj
  obtain ⟨_,hz,hc,he⟩ := Paced.latency y hv port pad consume u j hj
  have h : 1 ≤ L := (by have := budgetLog_min n m T ε; omega)
  exact ⟨hz.trans_le (Nat.pow_le_pow_right (by decide) (integer_stack r h)),
    hc.trans (by omega),he⟩

end Circuit

end CoulombDynamics.FinalTime.Maker
