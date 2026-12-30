module

public import CoulombDynamics.Execution.Approximation

/-!
# Occurrence-by-occurrence perturbations preserve the physical schedule
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix Fermion

open scoped Matrix.Norms.L2Operator

/-- Distinct occurrences of the same exact token may be rounded differently. -/
inductive Pointwise {W : Type} [Fintype W] [DecidableEq W] (δ : ℝ) :
    Program W → Program W → Prop
  | nil : Pointwise δ [] []
  | cons {p q : Program W} {a b : Gate W} (hs : b.support = a.support)
      (he : ‖b.eval-a.eval‖ ≤ δ) (h : Pointwise δ p q) : Pointwise δ (a::p) (b::q)

namespace Pointwise

variable {W : Type} [Fintype W] [DecidableEq W] {δ η : ℝ} {p q r s : Program W} {d : ℕ}

theorem length (h : Pointwise δ p q) : q.length = p.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

theorem support (h : Pointwise δ p q) : Program.support q = Program.support p := by
  induction h with
  | nil => rfl
  | cons hs _ _ ih => rw [Program.support_cons,Program.support_cons,hs,ih]

theorem split (h : Pointwise δ (p++r) s) :
    ∃ u v, s = u++v ∧ Pointwise δ p u ∧ Pointwise δ r v := by
  induction p generalizing s with
  | nil => exact ⟨[],s,rfl,.nil,h⟩
  | cons a p ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ q _ b hs he h =>
      obtain ⟨u,v,rfl,h₁,h₂⟩ := ih h
      exact ⟨b::u,v,rfl,.cons hs he h₁,h₂⟩

theorem depth (h : Pointwise δ p q) (hp : RunsIn p d) : RunsIn q d := by
  induction hp generalizing q with
  | empty => cases h; exact .empty
  | single a =>
    cases h with
    | cons _ _ h => cases h; exact .single _
  | serial _ _ ih jh =>
    obtain ⟨u,v,rfl,h₁,h₂⟩ := h.split
    exact (ih h₁).serial (jh h₂)
  | parallel _ _ hdis ih jh =>
    obtain ⟨u,v,rfl,h₁,h₂⟩ := h.split
    exact (ih h₁).parallel (jh h₂) (by rw [h₁.support,h₂.support]; exact hdis)
  | weaken _ h' ih => exact (ih h).weaken h'

theorem trans (h : Pointwise δ p q) (k : Pointwise η q r) : Pointwise (δ+η) p r := by
  induction h generalizing r with
  | nil => cases k; exact .nil
  | cons hs he _ ih =>
    cases k with
    | cons hs' he' k =>
      refine .cons (hs'.trans hs) ?_ (ih k)
      rw [add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he' he)

theorem mono (h : Pointwise δ p q) (k : δ ≤ η) : Pointwise η p q := by
  induction h with
  | nil => exact .nil
  | cons hs he _ ih => exact .cons hs (he.trans k) ih

theorem uniform (a : Approximation δ) (p : Program W) : Pointwise δ p (p.map a.gate) := by
  induction p with
  | nil => exact .nil
  | cons b _ ih => exact .cons (a.support b) (a.eval b) ih

end Pointwise

end CoulombDynamics.Execution
