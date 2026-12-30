module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Attached
public import CoulombDynamics.Workspace.Reflection

/-!
# Reflecting the signal with clean workspace

The input code can occupy any subset of the data words. The physical
test sees only the designated signal wires, independently of the data.
This file proves its full matrix action on the clean workspace.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Register

open Execution Matrix
open scoped Matrix.Norms.L2Operator Classical

variable {α β D I R : Type}

theorem projection_ket [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (x : β) :
    (encode e * (encode e)ᴴ) *ᵥ ket x = if x ∈ Set.range e then ket x else 0 := by
  split
  · rename_i h
    obtain ⟨i,rfl⟩ := h
    rw [← encode_ket, mulVec_mulVec, Matrix.mul_assoc, encode_isometry, Matrix.mul_one]
  · rename_i h
    have hz : (encode e)ᴴ *ᵥ ket x = 0 := by
      funext i
      have hne : x ≠ e i := fun he => h ⟨i,he.symm⟩
      simp [hne]
    rw [← mulVec_mulVec, hz, mulVec_zero]

theorem reflect_ket [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (x : β) :
    reflection (encode e) *ᵥ ket x =
      (if x ∈ Set.range e then (-1 : ℂ) else 1) • ket x := by
  rw [reflection, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, projection_ket]
  split
  · module
  · simp

abbrev Scratch (I : Type) [Fintype I] [Address I] := Fin (Fintype.card I + 1)

def test [Fintype I] [Address I] (e : I ↪ D) (minus : Bool) : Code (D ⊕ Scratch I) :=
  Code.onWires (Function.Embedding.sumMap e (Function.Embedding.refl _))
    (if minus then Workspace.Reflection.opposite I else Workspace.Reflection.reflect I)

theorem test_length [Fintype I] [Address I] (e : I ↪ D) (minus : Bool) :
    (test e minus).length ≤ 10 * Fintype.card I + 7 := by
  cases minus <;> simp [test]

variable [Fintype D] [DecidableEq D] [Fintype I] [Address I] [DecidableEq I]

theorem test_moves (e : I ↪ D) (minus : Bool) (x : Bits D) :
    SendsPhase (Code.compile (test e minus))
      (pad D (Scratch I) x) (pad D (Scratch I) x)
      (if minus then -(if x ∘ e = 0 then -1 else 1) else if x ∘ e = 0 then -1 else 1) := by
  have he : pad D (Scratch I) x ∘
      (Function.Embedding.sumMap e (Function.Embedding.refl (Scratch I))) = Sum.elim (x ∘ e) 0 := by
    funext i
    cases i <;> rfl
  rw [test, Code.compile_onWires]
  apply SendsPhase.onWires _ _ rfl
  rw [he]
  cases minus
  · exact Workspace.Reflection.reflect_sends _
  · exact Workspace.Reflection.opposite_sends _

def signed [Fintype α] [DecidableEq β] (minus : Bool) (A : Matrix β α ℂ) :=
  if minus then -reflection A else reflection A

theorem test_eval [Fintype α] [DecidableEq α] (e : I ↪ D) (f : α ↪ Bits D)
    (hf : ∀ x, x ∘ e = 0 ↔ x ∈ Set.range f) (minus : Bool) :
    Code.eval (test e minus) * encode (pad D (Scratch I)) =
      encode (pad D (Scratch I)) * signed minus (encode f) := by
  apply on_basis
  intro x
  have h := test_moves e minus x
  rw [SendsPhase] at h
  simp only [hf] at h
  rw [← mulVec_mulVec, encode_ket, ← mulVec_mulVec]
  change Program.eval _ *ᵥ _ = _
  rw [h]
  cases minus <;> simp [signed, Matrix.neg_mulVec, reflect_ket] <;>
    split <;> simp [Matrix.mulVec_neg]

omit [Fintype I] [DecidableEq I] in
theorem lift_eval [Fintype R] [DecidableEq R] (p : Code D) :
    Code.eval (Code.onWires Function.Embedding.inl p : Code (D ⊕ R)) * encode (pad D R) =
      encode (pad D R) * Code.eval p := by
  ext x i
  rw [Code.eval_onWires, place_left]
  have hz : ∀ y, x = pad D R y ↔ x ∘ Sum.inl = y ∧ x ∘ Sum.inr = 0 := by
    intro y
    rw [← (splitBits D R).injective.eq_iff]
    change (x ∘ Sum.inl, x ∘ Sum.inr) = (y, (0 : Bits R)) ↔ _
    rw [Prod.mk.injEq]
  have h : (Execution.tensor (Code.eval p) (1 : Operator R) * encode (pad D R)) x i =
      Code.eval p (x ∘ Sum.inl) i * (1 : Operator R) (x ∘ Sum.inr) 0 := by
    simp only [Matrix.mul_apply, encode_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  rw [h, Matrix.one_apply, Matrix.mul_apply]
  by_cases hu : x ∘ Sum.inr = 0 <;> simp [hz, hu]

end CoulombDynamics.Partition.Register
