module

public import CoulombDynamics.Execution.Relabel
public import CoulombDynamics.Execution.Basis

/-!
# Exact reversible changes of encoding around an approximate program
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix Fermion

variable {α β W : Type} [Fintype W] [DecidableEq W] [Fintype α]
    {p q : Program W} {e f : α ↪ Bits W} {A : Matrix α α ℂ} {ε : ℝ}
    {S : (α → ℂ) → Prop}

theorem sends_encode [DecidableEq α] (h : ∀ x : α, Sends p (e x) (f x)) :
    Program.eval p * encode e = encode f := by
  apply on_basis
  intro x
  rw [← mulVec_mulVec,encode_ket,encode_ket]
  exact h x

theorem Clean.recode (h : Clean f S p A ε) (hr : ∀ x : α, Sends q (e x) (f x)) :
    Clean e S (q ++ p ++ Program.inverse q) A ε := by
  classical
  have he := sends_encode hr
  have hi := sends_encode (fun x => (hr x).inverse)
  intro ψ hψ
  have h₁ : residual e (q ++ p ++ Program.inverse q) A ψ =
      Program.eval (Program.inverse q) *ᵥ residual f p A ψ := by
    simp only [residual,Program.eval_append,Matrix.mulVec_sub,Matrix.mulVec_mulVec,
      Matrix.mul_assoc,he,← Matrix.mul_assoc (Program.eval (Program.inverse q)) (encode f),hi]
  rw [h₁,ampNorm_unitary (Program.unitary _)]
  exact h ψ hψ

theorem Clean.pull [Fintype β] [DecidableEq β] {j : α ↪ β} {k : β ↪ Bits W}
    {U : Matrix β β ℂ} (h : Clean k (fun _ => True) p U ε)
    (ha : U * encode j = encode j * A) :
    Clean (j.trans k) S p A ε := by
  intro ψ _
  have h₁ : residual (j.trans k) p A ψ = residual k p U (encode j *ᵥ ψ) := by
    simp only [residual,encode_trans,Matrix.mulVec_mulVec,Matrix.mul_assoc,ha]
  rw [h₁]
  simpa only [ampNorm_encode] using h (encode j *ᵥ ψ) trivial

theorem Clean.reindex [Fintype β] [DecidableEq β] (j : α ≃ β) {k : β ↪ Bits W}
    {U : Matrix β β ℂ} (h : Clean k (fun _ => True) p U ε)
    (hu : ∀ x y, U (j x) (j y) = A x y) :
    Clean (j.toEmbedding.trans k) S p A ε := by
  classical
  apply h.pull
  ext a y
  obtain ⟨x,rfl⟩ := j.surjective a
  simpa [Matrix.mul_apply] using hu x y

end CoulombDynamics.Execution
