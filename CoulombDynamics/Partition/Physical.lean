module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Shell

/-!
# Three-call recovery on the physical bank

The gate list is obtained by inserting the actual forward and inverse
programs. Its accuracy is a clean isometry estimate on the original
binary encoding, including every signal and reflection wire.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.SignalPlan

open Matrix Execution
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {D S α : Type} {K : ℕ} (L : SignalPlan K)

def circuit [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (F I : Timed (Bank D S K)) := (L.segments D S).fill F I

theorem circuit_gates [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (F I : Timed (Bank D S K)) :
    (L.circuit F I).gates.length ≤ 26 * (Fintype.card S + K) + 86 +
      2 * F.gates.length + I.gates.length := by
  rw [circuit, Surround.fill_length]
  exact Nat.add_le_add_right (Nat.add_le_add_right (L.segments_work _ _) _) _

theorem circuit_depth [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (F I : Timed (Bank D S K)) :
    (L.circuit F I).depth ≤ 26 * (Fintype.card S + K) + 86 + 2 * F.depth + I.depth := by
  rw [circuit, Surround.fill_depth]
  exact Nat.add_le_add_right (Nat.add_le_add_right (L.segments_depth _ _) _) _

variable [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S] [Fintype α] [DecidableEq α]

theorem shell (e : α ↪ Bits D) :
    Shell (L.segments D S) (cleanBlank e S K) (cleanJoint e S K)
      (L.input α S false) (L.input α S true) := by
  refine ⟨L.start_eval (S:=S) e false, ?_, ?_, ?_⟩
  · dsimp only [segments, Timed.sequential]
    exact L.reflect_eval (S:=S) e true false
  · dsimp only [segments, Timed.sequential]
    exact L.reflect_eval (S:=S) e false true
  have h : (Program.eval (L.segments D S).leave.gates)ᴴ = Code.eval (L.start D S true) := by
    change (Code.eval (Code.inverse (L.start D S true)))ᴴ = _
    rw [Code.eval_inverse, Matrix.conjTranspose_conjTranspose]
  rw [h, L.start_eval]

theorem input_gram (α S : Type) [Fintype α] [DecidableEq α] [Fintype S] [Address S] [DecidableEq S]
    (upper : Bool) : (L.input α S upper)ᴴ * L.input α S upper = 1 :=
  tagged_gram _ _ _ (doubleInput_gram _ _ L.nonneg L.fits)
    L.active.property.1 L.active.property.2 (by cases upper <;> decide)

abbrev Untagged (α S : Type) (K : ℕ) := (α × Bits S) × (Fin K ⊕ Bool)

theorem circuit_error (e : α ↪ Bits D) (F I : Timed (Bank D S K))
    (W : Matrix (Untagged α S K) (Untagged α S K) ℂ) (M U : Matrix α α ℂ)
    (ha : 1/2 ≤ L.scale) (ha' : L.scale ≤ 1) (hp : L.active.val = forwardShare L.scale)
    (hw : Wᴴ * W = 1)
    (hblock : (doubleInput α (Bits S) L.coeff L.scale)ᴴ * W *
      doubleInput α (Bits S) L.coeff L.scale = (L.scale : ℂ) • M)
    (hu : Uᴴ * U = 1) {r s t : ℝ}
    (hF : ‖Program.eval F.gates * encode (cleanJoint e S K) -
      encode (cleanJoint e S K) * Partition.controlled W‖ ≤ r)
    (hI : ‖Program.eval I.gates * encode (cleanJoint e S K) -
      encode (cleanJoint e S K) * Partition.controlled W‖ ≤ s)
    (he : ‖M - U‖ ≤ t) :
    ‖Program.eval (L.circuit F I).gates * encode (cleanBlank e S K) -
      encode (cleanBlank e S K) * U‖ ≤ 2 * r + s + t * Real.sqrt (3 + t) := by
  refine (L.shell e).error _ U F I (L.input_gram _ _ _) (L.input_gram _ _ _)
    (controlled_unitary W hw) hF hI ?_
  simp only [input, hp, Bool.false_eq_true, ite_false, ite_true]
  exact (clean_recovery W _ M U _ t ha ha' hw
    (doubleInput_gram _ _ L.nonneg L.fits) hblock hu he).1

end CoulombDynamics.Partition.SignalPlan
