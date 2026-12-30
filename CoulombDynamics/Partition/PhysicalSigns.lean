module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Physical

/-!
# Signed interpolation from an unsigned routed call

The phase gates are controlled by the two local activation wires. A
routed subprogram already implements the designated active branch, so
its own list is neither copied nor subjected to another layer of controls.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.SignalPlan

open Matrix Execution
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {D S α : Type} {K A B : ℕ}

def phase (D S : Type) [Fintype S] [Address S] (K : ℕ) : Code (Bank D S K) :=
  Code.onWires Function.Embedding.inl (Tag.enable (Register.signGate (D ⊕ S) K))

theorem phase_length (D S : Type) [Fintype S] [Address S] (K : ℕ) :
    (phase D S K).length ≤ 25 * (K+1) := by
  rw [phase, Code.length_onWires]
  exact (Tag.enable_length _).trans_eq (by rw [Register.signGate_length])

variable [Fintype S] [Address S] [DecidableEq S] [DecidableEq D]

def withSign (P : Timed (Bank D S K)) :=
  P.serial (.sequential (Code.compile (phase D S K)))

theorem withSign_length (P : Timed (Bank D S K)) :
    (withSign P).gates.length ≤ P.gates.length + 25 * (K+1) := by
  simp only [withSign, Timed.serial, Timed.sequential, List.length_append, Code.length_compile]
  exact Nat.add_le_add_left (phase_length _ _ _) _

theorem withSign_depth (P : Timed (Bank D S K)) :
    (withSign P).depth ≤ P.depth + 25 * (K+1) := by
  simp only [withSign, Timed.serial, Timed.sequential, Code.length_compile]
  exact Nat.add_le_add_left (phase_length _ _ _) _

variable [Fintype D] [Fintype α] [DecidableEq α]

theorem phase_eval (e : α ↪ Bits D) :
    Code.eval (phase D S K) * encode (cleanJoint e S K) =
      encode (cleanJoint e S K) * Partition.controlled (Register.signs (α × Bits S) K) := by
  rw [phase, cleanJoint, encode_trans, ← Matrix.mul_assoc, Register.lift_eval,
    Matrix.mul_assoc, joint]
  have h := Register.signGate_encoded (K := K) (Register.pair e (Function.Embedding.refl (Bits S)))
  rw [Register.signal, Tag.enable_signal _ _ _ h, Matrix.mul_assoc]

def plain (W : Fin K → Bits S → Matrix α α ℂ) :=
  Partition.controlled (Register.unsigned (fun j => Matrix.blockDiagonal (W j)))

def weights (B A K : ℕ) (i : Fin K) := weight B A K i.val

omit [Fintype D] [DecidableEq D] [Address S] in
theorem correct_phase (hb : 2 ≤ B) (ha : 2 ≤ A) (W : Fin K → Bits S → Matrix α α ℂ) :
    Partition.controlled (Register.signs (α × Bits S) K) * plain W =
      Partition.controlled (doubleSelect (weights B A K) W) := by
  unfold weights
  rw [plain, doubleSelect, ← Register.signs_unsigned hb ha,
    Partition.controlled, Partition.controlled, Partition.controlled, ← Matrix.blockDiagonal_mul]
  congr 1
  funext k
  split <;> simp

theorem withSign_error (hb : 2 ≤ B) (ha : 2 ≤ A) (e : α ↪ Bits D)
    (W : Fin K → Bits S → Matrix α α ℂ) (P : Timed (Bank D S K)) :
    ‖Program.eval (withSign P).gates * encode (cleanJoint e S K) -
      encode (cleanJoint e S K) * Partition.controlled (doubleSelect (weights B A K) W)‖ =
    ‖Program.eval P.gates * encode (cleanJoint e S K) - encode (cleanJoint e S K) * plain W‖ := by
  have hg : Program.eval (withSign P).gates = Code.eval (phase D S K) * Program.eval P.gates :=
    Program.eval_append _ _
  rw [← norm_mul_isometry _ (Program.eval P.gates * encode (cleanJoint e S K) -
      encode (cleanJoint e S K) * plain W) (Code.unitary (phase D S K)).1, Matrix.mul_sub,
    ← Matrix.mul_assoc (Code.eval (phase D S K)) (encode _), phase_eval, Matrix.mul_assoc (encode _),
    correct_phase hb ha, hg, Matrix.mul_assoc]

end CoulombDynamics.Partition.SignalPlan
