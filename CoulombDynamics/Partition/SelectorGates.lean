module

public import CoulombDynamics.Partition.SignalGates

/-!
# The diagonal sign correction on an encoded selector

Only the unsigned controlled evolutions depend on the data. All signs,
including the two dummy phases, come from the same unary wire list.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Register

open Matrix Execution

variable {D S α : Type} {K B A : ℕ}

def signGate (D : Type) (K : ℕ) : Code (D ⊕ Fin (K+1)) :=
  Code.onWires Function.Embedding.inr (Wall.phase _)

theorem signGate_length (D : Type) (K : ℕ) : (signGate D K).length = K+1 := by
  simp [signGate, Wall.phase_length]

theorem sign_entry (j : Fin K ⊕ Bool) (x : Bits (Fin (K+1))) :
    Code.eval (Wall.phase (K+1)) x (Wall.label K j) =
      (-1 : ℂ) ^ (Wall.order K j).val * (if x = Wall.label K j then 1 else 0) := by
  simpa [ket_apply] using congrFun (Wall.phase_label j) x

variable [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]

def signs (α : Type) [DecidableEq α] (K : ℕ) :=
  Matrix.blockDiagonal (fun j : Fin K ⊕ Bool =>
    (-1 : ℂ) ^ (Wall.order K j).val • (1 : Matrix α α ℂ))

theorem signGate_encoded (e : α ↪ Bits D) :
    Code.eval (signGate D K) * encode (pair e (Wall.label K)) =
      encode (pair e (Wall.label K)) * signs α K := by
  ext x y
  obtain ⟨a,j⟩ := y
  have h (X : Operator (D ⊕ Fin (K+1))) :
      (X * encode (pair e (Wall.label K))) x (a,j) =
        X x (pair e (Wall.label K) (a,j)) := by simp [Matrix.mul_apply]
  rw [h, signGate, Code.eval_onWires, place_right, tensor_apply]
  change (1 : Operator D) (x ∘ Sum.inl) (e a) *
    Code.eval (Wall.phase (K+1)) (x ∘ Sum.inr) (Wall.label K j) = _
  rw [sign_entry, Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [signs, Matrix.blockDiagonal_apply, Matrix.one_apply, pair_iff, mul_ite, ite_mul]
  split_ifs <;> simp_all

def unsigned (W : Fin K → Matrix α α ℂ) :=
  Matrix.blockDiagonal (Sum.elim W (fun _ : Bool => 1))

theorem signs_unsigned (hb : 2 ≤ B) (ha : 2 ≤ A) (W : Fin K → Matrix α α ℂ) :
    signs α K * unsigned W = selector (fun i => weight B A K i.val) W := by
  rw [signs, unsigned, ← blockDiagonal_mul, selector]
  congr 1
  funext j
  rw [Wall.phase_sign hb ha, Matrix.smul_mul, one_mul]

/-- The sign gates compose with the whole unsigned selection. They do not
require a controlled copy of each child evolution. -/
theorem signGate_selection (hb : 2 ≤ B) (ha : 2 ≤ A) (e : α ↪ Bits D)
    (W : Fin K → Matrix α α ℂ) :
    Code.eval (signGate D K) * (encode (pair e (Wall.label K)) * unsigned W) =
      encode (pair e (Wall.label K)) * selector (fun i => weight B A K i.val) W := by
  rw [← Matrix.mul_assoc, signGate_encoded, Matrix.mul_assoc, signs_unsigned hb ha]

theorem double_selection [Fintype S] [DecidableEq S] (hb : 2 ≤ B) (ha : 2 ≤ A)
    (e : α ↪ Bits D) (W : Fin K → Bits S → Matrix α α ℂ) :
    Code.eval (signGate (D ⊕ S) K) *
        (encode (signal e S K) * unsigned (fun i => Matrix.blockDiagonal (W i))) =
      encode (signal e S K) * doubleSelect (fun i => weight B A K i.val) W :=
  signGate_selection hb ha (pair e (Function.Embedding.refl _)) _

end CoulombDynamics.Partition.Register
