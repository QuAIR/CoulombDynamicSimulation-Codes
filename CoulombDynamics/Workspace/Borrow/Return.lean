module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Pad

/-!
# Returning the borrowed wires

The inner call may have a clean-simulation error. The inverse extraction
is applied to its entire output. Its unitarity keeps the same error bound
without requiring exact clean-up by the inner call.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding
open CoulombDynamics.Fermion (ampNorm ampNorm_unitary ampNorm_add_le ampNorm_nonneg)

variable {D U W I : Type} {w : ℕ}

def recycle (p q : Code W) : Code W := p ++ q ++ Code.inverse p

theorem recycle_length (p q : Code W) : (recycle p q).length = 2*p.length + q.length := by
  simp only [recycle, List.length_append, Code.length_inverse]
  omega

variable [Fintype W] [DecidableEq W]

theorem recycle_error (p q : Code W) (A : Operator W)
    (hc : Commute A (Code.eval p)) (ψ : Bits W → ℂ) :
    ampNorm (Code.eval (recycle p q) *ᵥ ψ - A *ᵥ ψ) =
    ampNorm (Code.eval q *ᵥ (Code.eval p *ᵥ ψ) - A *ᵥ (Code.eval p *ᵥ ψ)) := by
  rw [← ampNorm_unitary (Code.unitary p), Matrix.mulVec_sub, recycle, Code.eval_append,
    Code.eval_append, Code.eval_inverse, mulVec_mulVec, ← Matrix.mul_assoc,
    show Code.eval p * (Code.eval p)ᴴ = 1 from (Code.unitary p).2, one_mul,
    mulVec_mulVec _ (Code.eval p) A, ← hc.eq, mulVec_mulVec, mulVec_mulVec]

/-- A promise error is charged once before and once after an entire unitary. -/
theorem imperfect_input {p : Code W} {A : Operator W} {ψ φ : Bits W → ℂ} {ε δ : ℝ}
    (hA : A ∈ unitaryGroup _ ℂ) (h : ampNorm (Code.eval p *ᵥ φ - A *ᵥ φ) ≤ ε)
    (hδ : ampNorm (ψ - φ) ≤ δ) :
    ampNorm (Code.eval p *ᵥ ψ - A *ᵥ ψ) ≤ ε + 2*δ := by
  have he : Code.eval p *ᵥ ψ - A *ᵥ ψ =
      (Code.eval p *ᵥ φ - A *ᵥ φ) + Code.eval p *ᵥ (ψ - φ) + -(A *ᵥ (ψ - φ)) := by
    simp only [Matrix.mulVec_sub]
    abel
  rw [he]
  refine (ampNorm_add_le _ _).trans ?_
  have hn : ampNorm (-(A *ᵥ (ψ - φ))) = ampNorm (ψ - φ) := by
    simpa [ampNorm] using ampNorm_unitary hA (ψ - φ)
  rw [hn]
  have he' := ampNorm_add_le (Code.eval p *ᵥ φ - A *ᵥ φ) (Code.eval p *ᵥ (ψ - φ))
  rw [ampNorm_unitary (Code.unitary p)] at he'
  linarith

namespace Bank

variable (B : Bank I W w)

def Avoids (f : D ↪ W) : Prop := (∀ i, Apart f (B.donor i)) ∧ Apart f B.scratch

def Supplies (t : Fin w) (f : U ↪ W) : Prop :=
  ∀ j, f j ∈ Set.range (B.outputs t) ∨ f j ∈ Set.range B.scratch

variable [Fintype D] [DecidableEq D]

theorem loan_commutes (t : Fin w) (l : List I) {f : D ↪ W}
    (h : B.Avoids f) (A : Operator D) : Commute (place f A) (Code.eval (B.loan t l)) := by
  induction l with
  | nil => simp [loan]
  | cons i l ih =>
    have hh : Apart f (attach _ _ (B.disjoint i)) := by
      rintro u (v|v|v)
      · exact h.1 i _ _
      · exact h.1 i _ _
      exact h.2 _ _
    rw [loan, List.flatMap_cons, Code.eval_append, borrow, Code.eval_onWires]
    exact ih.mul_right (place_commute hh _ _)

variable [Fintype I] [Address I] [Fintype U] [DecidableEq U]

def useAndReturn (t : Fin w) (f : D ⊕ U ↪ W) (q : Code (D ⊕ U)) : Code W :=
  recycle (B.collect t) (Code.onWires f q)

omit [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U] in
theorem useAndReturn_cost (t : Fin w) (f : D ⊕ U ↪ W) (q : Code (D ⊕ U)) :
    (B.useAndReturn t f q).length ≤
      2 * (Fintype.card I * (125*w^2 + 86*w + 4)) + q.length := by
  rw [useAndReturn, recycle_length, Code.length_onWires]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (B.collect_cost _)) _

theorem useAndReturn_clean (t : Fin w) (f : D ⊕ U ↪ W) {q : Code (D ⊕ U)}
    {A : Operator D} {ε : ℝ} (hε : 0 ≤ ε)
    (hq : Clean (pad D U) (fun _ => True) (Code.compile q) A ε)
    (hd : B.Avoids (inl.trans f)) (hu : B.Supplies t (inr.trans f))
    {ψ : Bits W → ℂ} (he : ∀ i, Negative (B.donor i) ψ) (hs : ZeroOn B.scratch ψ) :
    ampNorm (Code.eval (B.useAndReturn t f q) *ᵥ ψ - place (inl.trans f) A *ᵥ ψ)
      ≤ ε * ampNorm ψ := by
  obtain ⟨h₁,h₂⟩ := B.collect_clean t he hs
  have hz : ZeroOn (inr.trans f) (Code.eval (B.collect t) *ᵥ ψ) := by
    intro j
    rcases hu j with ⟨i,hi⟩ | ⟨i,hi⟩
    · rw [← hi]
      exact h₁ i
    rw [← hi]
    exact h₂ i
  have h := clean_placed hq hε f hz
  rw [ampNorm_unitary (Code.unitary _)] at h
  rw [useAndReturn, collect, recycle_error _ _ _ (B.loan_commutes t (Address.entries _) hd A)]
  exact h

end Bank

end CoulombDynamics.Workspace.Borrow
