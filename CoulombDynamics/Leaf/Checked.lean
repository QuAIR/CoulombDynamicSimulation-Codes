module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.ChannelError
public import CoulombDynamics.Workspace.Partial

/-!
# Reversible phase and admission circuit

A signed phase is computed and erased before moving the local data.
The second pass checks the proposed backward map and leaves a distinct
failure bit at every rejected address. Only these local registers are
copied by the reversible evaluator.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace Function.Embedding

structure Checked (I : Type) [Fintype I] [Address I] [DecidableEq I] (b : ℕ) where
  forward : Network I I
  backward : Network I I
  allow : Network I Unit
  angle : Network I (Signed b)
  step : ℝ

namespace Checked

set_option synthInstance.maxSize 1024

variable {I : Type} [Fintype I] [Address I] [DecidableEq I] {b : ℕ} (P : Checked I b)

abbrev Aux := Unit ⊕ Partial.Work P.forward P.backward P.allow ⊕ Signed b ⊕ P.angle.Mem

def angleWires : (I ⊕ Signed b ⊕ P.angle.Mem) ↪ (I ⊕ P.Aux) :=
  sumMap (Function.Embedding.refl I) (inr.trans inr)

def moveWires : ((I ⊕ Unit) ⊕ Partial.Work P.forward P.backward P.allow) ↪ (I ⊕ P.Aux) :=
  (Equiv.sumAssoc _ _ _).toEmbedding.trans
    (sumMap (Function.Embedding.refl I) (sumMap (Function.Embedding.refl Unit) inl))

def circuit : Code (I ⊕ P.Aux) :=
  Code.onWires P.angleWires (P.angle.kick (signedPhase b P.step)) ++
  Code.onWires P.moveWires (Partial.circuit P.forward P.backward P.allow)

def state (x : Bits I) (c : Bit) : Bits (I ⊕ P.Aux) :=
  Sum.elim x (Sum.elim (fun _ => c) 0)

@[simp] theorem state_zero (x : Bits I) : P.state x 0 = Sum.elim x 0 := by
  funext j
  rcases j with _|_|_ <;> rfl

theorem move_projection (x : Bits I) (c : Bit) :
    P.state x c ∘ P.moveWires = Sum.elim (Partial.flag x c) 0 := by
  funext j
  rcases j with (_|_)|_ <;> rfl

theorem rest_state (x y : Bits I) (c : Bit) :
    rest P.moveWires (P.state y c) = rest P.moveWires (P.state x 0) := by
  apply (rest_eq_iff _ _ _).mpr
  rintro (i|i|i) hi
  · exact False.elim (hi ⟨.inl (.inl i), rfl⟩)
  · exact False.elim (hi ⟨.inl (.inr i), rfl⟩)
  · rfl

abbrev ok (x : Bits I) := Partial.accepted P.forward P.backward P.allow x

def destination (x : Bits I) :=
  if P.ok x then P.state (P.forward.run x) 0 else P.state x 1

def phase (x : Bits I) := P.step * signedValue (P.angle.run x)

theorem sends (x : Bits I) :
    SendsPhase (Code.compile P.circuit) (Sum.elim x 0) (P.destination x) (cis (P.phase x)) := by
  have hp : Phases (Code.onWires P.angleWires (P.angle.kick (signedPhase b P.step)))
      (Sum.elim x 0) (P.phase x) := by
    apply Phases.onWires
    have he : Sum.elim x (0 : Bits P.Aux) ∘ P.angleWires =
        Sum.elim x (0 : Bits (Signed b ⊕ P.angle.Mem)) := by
      funext i
      cases i <;> rfl
    rw [he]
    exact P.angle.kick_signed _ _
  have hm : Sends (Code.compile (Code.onWires P.moveWires
      (Partial.circuit P.forward P.backward P.allow))) (Sum.elim x 0) (P.destination x) := by
    rw [Code.compile_onWires, ← P.state_zero]
    apply Sends.onWires
    · have h := Partial.circuit_moves P.forward P.backward P.allow x
      rw [P.move_projection, destination]
      split
      next he => rw [P.move_projection]; rwa [ite_eq_left he] at h
      next he => rw [P.move_projection]; rwa [ite_eq_right he] at h
    · unfold destination
      split <;> apply rest_state
  rw [circuit, Code.compile_append]
  have h := SendsPhase.append (p := Code.compile _) (a := cis (P.phase x)) hp hm.phase
  rwa [mul_one] at h

theorem projected (x y : Bits I) :
    Code.eval P.circuit (Sum.elim y 0) (Sum.elim x 0) =
      if P.ok x ∧ P.forward.run x = y then cis (P.phase x) else 0 := by
  have h := congrFun (P.sends x) (Sum.elim y 0)
  rw [mulVec_ket, Pi.smul_apply, ket_apply, smul_eq_mul] at h
  rw [show Code.eval P.circuit = Program.eval (Code.compile P.circuit) from rfl, h, destination]
  by_cases ho : P.ok x
  · have he : (Sum.elim y (0 : Bits P.Aux) = Sum.elim (P.forward.run x) 0) ↔
        P.forward.run x = y :=
      ⟨fun h => funext fun i => (congrFun h (Sum.inl i)).symm, fun h => by rw [h]⟩
    simp [ho, he]
  · have he : Sum.elim y (0 : Bits P.Aux) ≠ P.state x 1 :=
      fun h => zero_ne_one (congrFun h (Sum.inr (Sum.inl ())))
    simp [ho, he]

def budget := Partial.bound P.forward P.backward P.allow + P.angle.size + b + 2

theorem length : P.circuit.length ≤ 2*P.budget := by
  rw [circuit, List.length_append, Code.length_onWires, Code.length_onWires,
    Network.length_kick, length_signedPhase, budget]
  have := Partial.circuit_length P.forward P.backward P.allow
  have := P.angle.cost_le
  omega

theorem width : Fintype.card P.Aux ≤ P.budget := by
  unfold Aux
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sum,
    Fintype.card_sum (α := Signed b)]
  unfold Signed
  rw [Fintype.card_sum (α := Unit) (β := Fin b),
    Fintype.card_unit, Fintype.card_fin, budget]
  have := Partial.card_work P.forward P.backward P.allow
  have h := P.angle.memory_le
  unfold Network.memory at h
  omega

end Checked
end CoulombDynamics.Leaf
