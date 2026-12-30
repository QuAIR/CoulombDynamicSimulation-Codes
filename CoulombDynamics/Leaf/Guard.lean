module

public import CoulombDynamics.Leaf.ReadTime

/-!
# Protecting inactive windows

One copied control wire turns a leaf off exactly on the inactive sector.
On enabled data, the uncomputation can act on arbitrary residuals because
the target operation preserves the legal sector.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Fermion

namespace Guard

variable {ι W D A : Type} [Fintype ι] [DecidableEq ι]
  [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]

def pin (W : Type) (b : Bit) : Bits W ↪ Bits (W ⊕ Unit) where
  toFun x := Sum.elim x (fun _ => b)
  inj' := fun _ _ h => funext fun j => congrFun h (.inl j)

def copy (i : W) : Code (W ⊕ Unit) := [.two (.inr ()) (.inl i) (by simp) 1 notPulse]

theorem copy_sends (i : W) (x : Bits W) :
    Sends (Code.compile (copy i)) (pin W 0 x) (pin W (x i) x) := by
  have h := binary_not (.inr ()) (.inl i) (by simp) 1 (pin W 0 x)
  change Sends _ _ (if x i = 1 then Function.update (pin W 0 x) (.inr ()) (flipBit 0) else _) at h
  by_cases hi : x i = 1
  · rw [ite_eq_left hi] at h
    rw [hi]
    convert h using 1
    · rfl
    funext j
    rcases j with j | ⟨⟩
    · rw [Function.update_of_ne (by simp)]
      rfl
    · rw [Function.update_self]
      rfl
  · have hz : x i = 0 := by revert hi; generalize x i = b; fin_cases b <;> decide
    rw [ite_eq_right hi] at h
    rw [hz]
    exact h

theorem eval_control (p : Code W) (b : Bit) :
    Code.eval (Code.control 1 p) * encode (pin W b) =
      encode (pin W b) * (if b = 1 then Code.eval p else 1) := by
  apply on_basis
  intro x
  rw [← mulVec_mulVec, encode_ket, ← mulVec_mulVec, sum_column (if b = 1 then Code.eval p else 1),
    Matrix.mulVec_sum, Code.eval_control]
  simp_rw [Matrix.mulVec_smul, encode_ket]
  exact Network.controlled_column 1 _ (fun _ => b) x

def guard (i : W) (p : Code W) : Code (W ⊕ Unit) :=
  copy i ++ Code.control 1 p ++ Code.inverse (copy i)

omit [Fintype W] [DecidableEq W] in
theorem guard_length (i : W) (p : Code W) : (guard i p).length ≤ 5*p.length + 2 := by
  simp only [guard, List.length_append, Code.length_inverse]
  have hc : (copy i).length = 1 := rfl
  have h := Code.length_control 1 p
  omega

theorem guard_off (i : W) (p : Code W) (x : Bits W) (hx : x i ≠ 1) :
    Sends (Code.compile (guard i p)) (pin W 0 x) (pin W 0 x) := by
  have h := copy_sends i x
  rw [guard, Code.compile_append, Code.compile_append]
  have h' : Sends (Code.compile (Code.inverse (copy i))) (pin W (x i) x) (pin W 0 x) := by
    change Code.eval (Code.inverse (copy i)) *ᵥ _ = _
    rw [Code.eval_inverse]
    have hu := h.inverse
    rw [Sends, Program.eval_inverse] at hu
    exact hu
  refine (h.append ?_).append h'
  change Code.eval (Code.control 1 p) *ᵥ ket (pin W (x i) x) = _
  rw [← encode_ket, mulVec_mulVec, eval_control, ite_eq_right hx, Matrix.mul_one, encode_ket]

theorem guard_clean {e : ι ↪ Bits W} {U : Matrix ι ι ℂ}
    {S : (ι → ℂ) → Prop} {ε : ℝ}
    (i : W) (p : Code W) (he : ∀ x, e x i = 1)
    (hc : Clean e S (Code.compile p) U ε) :
    Clean (e.trans (pin W 0)) S (Code.compile (guard i p)) U ε := by
  let B := Code.eval (copy i)
  let E := encode (e.trans (pin W 0))
  have hb : B * E = encode (pin W 1) * encode e := by
    apply on_basis
    intro x
    rw [← mulVec_mulVec, ← mulVec_mulVec, encode_ket, encode_ket, encode_ket]
    have hs := copy_sends i (e x)
    rw [he x] at hs
    exact hs
  have hu : Bᴴ * B = 1 := (Code.unitary _).1
  have hi : Bᴴ * (encode (pin W 1) * encode e) = E := by
    rw [← hb, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  intro ψ hψ
  have hr : residual (e.trans (pin W 0)) (Code.compile (guard i p)) U ψ =
      Bᴴ *ᵥ (encode (pin W 1) *ᵥ residual e (Code.compile p) U ψ) := by
    change Code.eval (guard i p) *ᵥ (E *ᵥ ψ) - E *ᵥ (U *ᵥ ψ) =
      Bᴴ *ᵥ (encode (pin W 1) *ᵥ (Code.eval p *ᵥ (encode e *ᵥ ψ) - encode e *ᵥ (U *ᵥ ψ)))
    rw [guard, Code.eval_append, Code.eval_append, Code.eval_inverse, Matrix.mulVec_sub,
      Matrix.mulVec_sub]
    simp only [mulVec_mulVec]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hb, ← Matrix.mul_assoc (Code.eval (Code.control 1 p)),
      eval_control, ite_eq_left rfl]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (encode (pin W 1)) (encode e), ← Matrix.mul_assoc Bᴴ _ U, hi]
  rw [hr, ampNorm_unitary (show Bᴴ ∈ unitaryGroup _ ℂ from
    (by rw [Matrix.mem_unitaryGroup_iff]
        change Bᴴ * Bᴴᴴ = 1
        rw [Matrix.conjTranspose_conjTranspose]
        exact hu)), ampNorm_encode]
  exact hc ψ hψ

end Guard
end CoulombDynamics.Leaf
