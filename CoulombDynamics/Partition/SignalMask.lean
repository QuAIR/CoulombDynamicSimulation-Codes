module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Masked
public import CoulombDynamics.Partition.OuterCircuit

/-!
# Lifting a restriction through the complete signal

An invariant restriction can be imposed on the data without any
restriction on the seed, interpolation index or activation label.
This is the form needed when some work bits are borrowed.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.SignalPlan

open Matrix Execution
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {D S α β J : Type} {K A B : ℕ} {L : SignalPlan K}

def mask (P : Matrix α α ℂ) (S : Type) [Fintype S] [Address S] (K : ℕ) :
    Matrix (Joint α S K) (Joint α S K) ℂ :=
  Matrix.blockDiagonal fun _ : Fin 4 =>
    Matrix.blockDiagonal fun _ : Fin K ⊕ Bool =>
      Matrix.blockDiagonal fun _ : Bits S => P

theorem mask_stack [Fintype α] [Fintype β] [Fintype J] [DecidableEq J]
    (P : Matrix α α ℂ) (Q : Matrix β β ℂ) (U : J → Matrix β α ℂ)
    (h : ∀ j, Q * U j = U j * P) :
    Matrix.blockDiagonal (fun _ : J => Q) * stack U = stack U * P := by
  rw [blockDiagonal_stack]
  ext x i
  simp only [stack, of_apply, Matrix.mul_apply]
  exact congrFun (congrArg (fun M => M x.1) (h x.2)) i

theorem mask_prepare [Fintype α] [Fintype β] [Fintype J] [DecidableEq J]
    (P : Matrix α α ℂ) (Q : Matrix β β ℂ) (E : Matrix β α ℂ) (p : J → ℝ)
    (h : Q * E = E * P) :
    Matrix.blockDiagonal (fun _ : J => Q) * Partition.prepare E p =
      Partition.prepare E p * P :=
  mask_stack _ _ _ fun _ => by rw [Matrix.mul_smul, Matrix.smul_mul, h]

variable [Fintype S] [Address S] [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
theorem mask_self (P : Matrix α α ℂ) (hp : Pᴴ = P) : (mask P S K)ᴴ = mask P S K := by
  simp only [mask, Matrix.blockDiagonal_conjTranspose, hp]

variable [DecidableEq S]

theorem mask_input (P : Matrix α α ℂ) (upper : Bool) :
    mask P S K * L.input α S upper = L.input α S upper * P := by
  have hs : Matrix.blockDiagonal (fun _ : Bits S => P) * seedInput α (Bits S) =
      seedInput α (Bits S) * P :=
    mask_prepare _ _ _ _ (by rw [Matrix.mul_one, Matrix.one_mul])
  have hi := mask_prepare _ _ _ (selectLaw L.coeff L.scale) hs
  rw [mask, input, tagged]
  apply mask_stack
  intro j
  unfold labelMap doubleInput
  split_ifs <;> simp only [Matrix.mul_smul, Matrix.smul_mul, hi, Matrix.mul_zero, Matrix.zero_mul]

theorem mask_controlled (P : Matrix α α ℂ) (d : Fin K → ℝ)
    (W : Fin K → Bits S → Matrix α α ℂ)
    (hw : ∀ i z, P * W i z = W i z * P) :
    mask P S K * Partition.controlled (doubleSelect d W) =
      Partition.controlled (doubleSelect d W) * mask P S K := by
  rw [mask, Partition.controlled, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  congr 1
  funext k
  split
  · rw [doubleSelect, selector, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1
    funext j
    rcases j with i | t
    · have he : Matrix.blockDiagonal (fun _ : Bits S => P) * Matrix.blockDiagonal (W i) =
          Matrix.blockDiagonal (W i) * Matrix.blockDiagonal (fun _ : Bits S => P) := by
        simp only [← Matrix.blockDiagonal_mul, hw]
      rw [signedCall]
      split <;> simp [he]
    · cases t <;> simp [signedCall]
  · simp

variable [Fintype D] [DecidableEq D]

theorem withSign_mask (hb : 2 ≤ B) (ha : 2 ≤ A) (e : α ↪ Bits D)
    (W : Fin K → Bits S → Matrix α α ℂ) (F : Timed (Bank D S K)) (P : Matrix α α ℂ) :
    ‖(Program.eval (withSign F).gates * encode (cleanJoint e S K) -
      encode (cleanJoint e S K) * Partition.controlled (doubleSelect (weights B A K) W)) *
      mask P S K‖ =
    ‖(Program.eval F.gates * encode (cleanJoint e S K) - encode (cleanJoint e S K) * plain W) *
      mask P S K‖ := by
  have hg : Program.eval (withSign F).gates = Code.eval (phase D S K) * Program.eval F.gates :=
    Program.eval_append _ _
  rw [← norm_mul_isometry _ ((Program.eval F.gates * encode (cleanJoint e S K) -
      encode (cleanJoint e S K) * plain W) * mask P S K) (Code.unitary (phase D S K)).1,
    ← Matrix.mul_assoc (Code.eval (phase D S K)) (_ - _), Matrix.mul_sub,
    ← Matrix.mul_assoc (Code.eval (phase D S K)) (encode _), phase_eval, Matrix.mul_assoc (encode _),
    correct_phase hb ha, hg, Matrix.mul_assoc (Code.eval (phase D S K)) (Program.eval _)]

end CoulombDynamics.Partition.SignalPlan
