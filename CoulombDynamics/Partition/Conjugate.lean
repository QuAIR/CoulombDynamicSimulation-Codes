module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.CleanReflection

/-!
# Conjugating a clean test by the preparation gates

Two intertwining equalities are used. The adjoint equality keeps the
proof valid when the encoded data occupy a proper subspace of the wires.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Register

open Matrix Execution Function.Embedding

variable {D I α β γ δ : Type}

def conjugate [Fintype I] [Address I] (e : I ↪ D) (p : Code D) (minus : Bool) : Code (D ⊕ Scratch I) :=
  Code.onWires inl (Code.inverse p) ++ test e minus ++ Code.onWires inl p

theorem conjugate_length [Fintype I] [Address I] (e : I ↪ D) (p : Code D) (minus : Bool) :
    (conjugate e p minus).length ≤ 2 * p.length + 10 * Fintype.card I + 7 := by
  rw [conjugate, List.length_append, List.length_append, Code.length_onWires,
    Code.length_onWires, Code.length_inverse]
  have := test_length e minus
  omega

theorem signed_transform [Fintype α] [Fintype β] [DecidableEq β] (minus : Bool)
    (A : Matrix β α ℂ) (P : Matrix β β ℂ) (hp : P * Pᴴ = 1) :
    P * signed minus A * Pᴴ = signed minus (P * A) := by
  cases minus <;> simp only [signed, Bool.false_eq_true, ite_true, ite_false, reflection,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, hp, Matrix.mul_assoc]

theorem signed_restrict [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq δ] (minus : Bool)
    (A : Matrix β α ℂ) (B : Matrix δ γ ℂ) (F : Matrix α γ ℂ) (G : Matrix β δ ℂ)
    (h : A * F = G * B) (h' : Aᴴ * G = F * Bᴴ) :
    signed minus A * G = G * signed minus B := by
  have he : A * Aᴴ * G = G * (B * Bᴴ) := by
    rw [Matrix.mul_assoc, h', ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  cases minus <;> simp only [signed, Bool.false_eq_true, ite_true, ite_false, reflection,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, he]

variable [Fintype D] [DecidableEq D] [Fintype I] [Address I] [DecidableEq I]

theorem conjugate_eval [Fintype α] [DecidableEq α] (e : I ↪ D) (f : α ↪ Bits D)
    (hf : ∀ x, x ∘ e = 0 ↔ x ∈ Set.range f) (p : Code D) (minus : Bool) :
    Code.eval (conjugate e p minus) * encode (pad D (Scratch I)) =
      encode (pad D (Scratch I)) * signed minus (Code.eval p * encode f) := by
  have hp : Code.eval p * (Code.eval p)ᴴ = 1 := (Code.unitary p).2
  rw [conjugate, Code.eval_append, Code.eval_append, Matrix.mul_assoc, Matrix.mul_assoc,
    lift_eval, ← Matrix.mul_assoc (Code.eval (test e minus)), test_eval e f hf,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, lift_eval, Code.eval_inverse,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Code.eval p),
    signed_transform _ _ _ hp]

theorem conjugate_encoded [Fintype α] [DecidableEq α] [Fintype γ] [Fintype δ] [DecidableEq δ]
    (e : I ↪ D) (f : α ↪ Bits D) (hf : ∀ x, x ∘ e = 0 ↔ x ∈ Set.range f)
    (p : Code D) (minus : Bool) (s : δ ↪ Bits D)
    (E : Matrix δ γ ℂ) (F : Matrix α γ ℂ)
    (h : (Code.eval p * encode f) * F = encode s * E)
    (h' : (Code.eval p * encode f)ᴴ * encode s = F * Eᴴ) :
    Code.eval (conjugate e p minus) * encode (s.trans (pad D (Scratch I))) =
      encode (s.trans (pad D (Scratch I))) * signed minus E := by
  rw [encode_trans, ← Matrix.mul_assoc, conjugate_eval e f hf, Matrix.mul_assoc,
    signed_restrict _ _ _ _ _ h h', Matrix.mul_assoc]

end CoulombDynamics.Partition.Register
