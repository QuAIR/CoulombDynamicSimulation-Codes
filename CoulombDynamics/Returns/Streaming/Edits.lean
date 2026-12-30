module

public import CoulombDynamics.Returns.Streaming.Precision
public import CoulombDynamics.Uniform.Rotation.Tape

/-!
# Cut-preserving local replacements of a physical return circuit
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

open CoulombDynamics.Frame CoulombDynamics.Uniform.Rotation

variable {W : Type} [Fintype W] [DecidableEq W] {δ η : ℝ}

inductive Edits (δ : ℝ) : Timeline W → Timeline W → Prop
  | nil : Edits δ [] []
  | cons {l k : Timeline W} {p q : Program W} (t : ℝ)
      (hp : Execution.Pointwise δ p q) (h : Edits δ l k) :
      Edits δ (⟨t,p⟩::l) (⟨t,q⟩::k)

namespace Edits

variable {l k r u v : Timeline W}

theorem gaps (h : Edits δ l k) : k.gaps = l.gaps := by
  induction h with
  | nil => rfl
  | cons t _ _ ih => rw [Timeline.gaps_cons,Timeline.gaps_cons,ih]

theorem word (h : Edits δ l k) : Execution.Pointwise δ l.word k.word := by
  have aux {p q p' q' : Program W} (hp : Execution.Pointwise δ p p')
      (hq : Execution.Pointwise δ q q') : Execution.Pointwise δ (p++q) (p'++q') := by
    induction hp with
    | nil => exact hq
    | cons hs he _ ih => exact .cons hs he ih
  induction h with
  | nil => exact .nil
  | cons _ hp _ ih => exact aux hp ih

theorem split (h : Edits δ l (u++v)) :
    ∃ x y : Timeline W, l = x++y ∧ Edits δ x u := by
  induction u generalizing l with
  | nil => exact ⟨[],l,rfl,.nil⟩
  | cons z u ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons a _ p _ t hp hl =>
      obtain ⟨x,y,rfl,hu⟩ := ih hl
      exact ⟨⟨t,p⟩::x,y,rfl,.cons _ hp hu⟩

theorem trans (h : Edits δ l k) (g : Edits η k r) : Edits (δ+η) l r := by
  induction h generalizing r with
  | nil => cases g; exact .nil
  | cons _ hp _ ih =>
    cases g with
    | cons _ hq g => exact .cons _ (hp.trans hq) (ih g)

theorem mono (h : Edits δ l k) (hd : δ ≤ η) : Edits η l k := by
  induction h with
  | nil => exact .nil
  | cons _ hp _ ih => exact .cons _ (hp.mono hd) ih

end Edits

end CoulombDynamics.Returns.Streaming
