module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.SignalReflection
public import CoulombDynamics.Partition.Prefix

/-!
# Physical gates around the three calls

All four local segments use the same signal and reflection workspace.
The forward and inverse calls remain separate inserted programs. No
extra control is added to an inserted program by the surrounding gates.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.SignalPlan

open Matrix Execution
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {D S α : Type} {K : ℕ} (L : SignalPlan K)

abbrev Bank (D S : Type) [Fintype S] [Address S] (K : ℕ) := Wires D S K ⊕ Work S K

def cleanBlank (e : α ↪ Bits D) (S : Type) [Fintype S] [Address S] (K : ℕ) : α ↪ Bits (Bank D S K) :=
  (blank e S K).trans (pad _ (Work S K))

def start (D S : Type) [Fintype S] [Address S] (upper : Bool) : Code (Bank D S K) :=
  Code.onWires Function.Embedding.inl (L.prepare D S upper)

def segments (D S : Type) [DecidableEq D] [Fintype S] [Address S] [DecidableEq S] : Surround (Bank D S K) where
  enter := .sequential (Code.compile (L.start D S false))
  toInverse := .sequential (Code.compile (L.reflect D S true false))
  toLast := .sequential (Code.compile (L.reflect D S false true))
  leave := .sequential (Code.compile (Code.inverse (L.start D S true)))

theorem bank_card (D S : Type) [Fintype D] [Fintype S] [Address S] (K : ℕ) :
    Fintype.card (Bank D S K) = Fintype.card D + 2 * (Fintype.card S + K) + 7 := by
  change Fintype.card (Wires D S K ⊕ Work S K) = _
  rw [Fintype.card_sum, work_count]
  simp only [Wires, Tag.Wires, Register.Wires, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

theorem start_length (D S : Type) [Fintype S] [Address S] (upper : Bool) :
    (L.start D S upper).length = Fintype.card S + K + 2 := by
  rw [start, Code.length_onWires, prepare_length]

theorem segments_work (D S : Type) [DecidableEq D] [Fintype S] [Address S] [DecidableEq S] :
    (L.segments D S).localGates ≤ 26 * (Fintype.card S + K) + 86 := by
  simp only [Surround.localGates, segments, Timed.sequential, Code.length_compile,
    Code.length_inverse, start_length]
  have h1 := L.reflect_length D S true false
  have h2 := L.reflect_length D S false true
  omega

theorem segments_depth (D S : Type) [DecidableEq D] [Fintype S] [Address S] [DecidableEq S] :
    (L.segments D S).localDepth ≤ 26 * (Fintype.card S + K) + 86 :=
  by simpa only [Surround.localDepth,Surround.localGates,segments,Timed.sequential] using
    L.segments_work D S

variable [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S] [Fintype α] [DecidableEq α]

theorem start_eval (e : α ↪ Bits D) (upper : Bool) :
    Code.eval (L.start D S upper) * encode (cleanBlank e S K) =
      encode (cleanJoint e S K) * L.input α S upper := by
  rw [start, cleanBlank, cleanJoint, encode_trans, encode_trans, ← Matrix.mul_assoc,
    Register.lift_eval, Matrix.mul_assoc, L.prepare_eval, Matrix.mul_assoc]

theorem first_eval (e : α ↪ Bits D) :
    (L.segments D S).prefix₁ (encode (cleanBlank e S K)) =
      encode (cleanJoint e S K) * L.input α S false := L.start_eval e false

theorem second_eval (e : α ↪ Bits D) (F : Operator (Bank D S K))
    (X : Matrix (Joint α S K) (Joint α S K) ℂ)
    (hF : F * encode (cleanJoint e S K) = encode (cleanJoint e S K) * X) :
    (L.segments D S).prefix₂ (encode (cleanBlank e S K)) F =
      encode (cleanJoint e S K) *
        (reflection (L.input α S true) * (X * L.input α S false)) := by
  rw [Surround.prefix₂, first_eval, ← Matrix.mul_assoc F, hF, Matrix.mul_assoc]
  have ht : Program.eval (L.segments D S).toInverse.gates * encode (cleanJoint e S K) =
      encode (cleanJoint e S K) * reflection (L.input α S true) := L.reflect_eval e true false
  rw [← Matrix.mul_assoc, ht, Matrix.mul_assoc]

theorem third_eval (e : α ↪ Bits D) (F I : Operator (Bank D S K))
    (X Y : Matrix (Joint α S K) (Joint α S K) ℂ)
    (hF : F * encode (cleanJoint e S K) = encode (cleanJoint e S K) * X)
    (hI : Iᴴ * encode (cleanJoint e S K) = encode (cleanJoint e S K) * Yᴴ) :
    (L.segments D S).prefix₃ (encode (cleanBlank e S K)) F I =
      encode (cleanJoint e S K) *
        (-reflection (L.input α S false) *
          (Yᴴ * (reflection (L.input α S true) * (X * L.input α S false)))) := by
  rw [Surround.prefix₃, second_eval _ _ _ _ hF, ← Matrix.mul_assoc Iᴴ, hI, Matrix.mul_assoc]
  have ht : Program.eval (L.segments D S).toLast.gates * encode (cleanJoint e S K) =
      encode (cleanJoint e S K) * -reflection (L.input α S false) := L.reflect_eval e false true
  rw [← Matrix.mul_assoc, ht, Matrix.mul_assoc]

end CoulombDynamics.Partition.SignalPlan
