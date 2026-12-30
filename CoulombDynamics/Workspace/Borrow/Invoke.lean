module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Codes

/-!
# Borrowing for an arbitrary encoded program

The child can use any register encoding, including a direct sum over
layouts. Its error is charged once, with no postselection on clearing
the borrowed bits. The cost formula counts both the loan and its return.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding
open CoulombDynamics.Fermion (ampNorm ampNorm_unitary)
open scoped Matrix.Norms.L2Operator

variable {D U W I : Type} {α : Type*} {w : ℕ}

def sandwich (p q : Program W) := p ++ q ++ Program.inverse p

theorem sandwich_length (p q : Program W) :
    (sandwich p q).length = 2*p.length+q.length := by
  simp only [sandwich,List.length_append,Program.length_inverse]
  omega

variable [Fintype W] [DecidableEq W]

theorem sandwich_error (p q : Program W) (ψ φ : Bits W → ℂ) :
    ampNorm (Program.eval (sandwich p q) *ᵥ ψ - φ) =
    ampNorm (Program.eval q *ᵥ (Program.eval p *ᵥ ψ) - Program.eval p *ᵥ φ) := by
  rw [← ampNorm_unitary (Program.unitary p),Matrix.mulVec_sub,sandwich,Program.eval_append,
    Program.eval_inverse,Program.eval_append,mulVec_mulVec,← Matrix.mul_assoc,
    show Program.eval p * (Program.eval p)ᴴ = 1 from (Program.unitary p).2,one_mul,mulVec_mulVec]

namespace Bank

variable (B : Bank I W w) [Fintype I] [Address I]

def invoke (t : Fin w) (f : D ⊕ U ↪ W) (q : Program (D ⊕ U)) : Program W :=
  sandwich (Code.compile (B.collect t)) (Program.onWires f q)

omit [Fintype W] [DecidableEq W] in
theorem invoke_cost (t : Fin w) (f : D ⊕ U ↪ W) (q : Program (D ⊕ U)) :
    (B.invoke t f q).length ≤
      2 * (Fintype.card I * (125*w^2 + 86*w + 4)) + q.length := by
  rw [invoke,sandwich_length,Program.length_onWires,Code.length_compile]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (B.collect_cost _)) _

variable [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U]
  [Fintype α] [DecidableEq α]

theorem invoke_bound (t : Fin w) (f : D ⊕ U ↪ W)
    {e : α ↪ Bits D} {V : Matrix α α ℂ} {q : Program (D ⊕ U)} {η : ℝ}
    (hq : ‖Program.eval q * encode (e.trans (pad D U)) -
      encode (e.trans (pad D U)) * V‖ ≤ η)
    (hd : B.Avoids (inl.trans f)) (hu : B.Supplies t (inr.trans f))
    {ψ : Bits W → ℂ} (hv : Valid (inl.trans f) e ψ)
    (he : ∀ i, Negative (B.donor i) ψ) (hs : ZeroOn B.scratch ψ) :
    ampNorm (Program.eval (B.invoke t f q) *ᵥ ψ -
      place (inl.trans f) (encoded e V) *ᵥ ψ) ≤ η * ampNorm ψ := by
  obtain ⟨h₁,h₂⟩ := B.collect_clean t he hs
  have hz : ZeroOn (inr.trans f) (Code.eval (B.collect t) *ᵥ ψ) := by
    intro j
    rcases hu j with ⟨i,hi⟩ | ⟨i,hi⟩
    · rw [← hi]
      exact h₁ i
    rw [← hi]
    exact h₂ i
  have hv' : Valid (inl.trans f) e (Code.eval (B.collect t) *ᵥ ψ) :=
    B.loan_valid t _ hd hv
  have hh := clean_placed_codes (Clean.of_operator hq) ((norm_nonneg _).trans hq) f hv' hz
  rw [ampNorm_unitary (Code.unitary _)] at hh
  rw [invoke,sandwich_error,← Code.eval, collect, mulVec_mulVec _ (Code.eval _),
    ← (B.loan_commutes t (Address.entries _) hd (encoded e V)).eq,← mulVec_mulVec]
  exact hh

end Bank

end CoulombDynamics.Workspace.Borrow
