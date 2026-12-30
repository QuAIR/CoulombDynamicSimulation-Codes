module

public import CoulombDynamics.Execution.Implementation

/-!
# Combining implementations without changing the register layout
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model Matrix

variable {n m g w w' d d' : ℕ} {G G' ε δ : ℝ} {A B : Op n m g}
    {S S' : (Config n m g → ℂ) → Prop}

open scoped Matrix.Norms.L2Operator

theorem AtDepth.identity (S : (Config n m g → ℂ) → Prop) (w : ℕ) :
    AtDepth S 1 0 w 0 0 :=
  ⟨[],Clean.nil _ _,by simp,RunsIn.empty⟩

theorem AtDepth.mono (h : AtDepth S A ε w G d) (he : ε ≤ δ) (hw : w ≤ w')
    (hg : G ≤ G') (hd : d ≤ d') : AtDepth S A δ w' G' d' := by
  obtain ⟨p,hp,hg',hd'⟩ := h
  exact AtDepth.of_program p (hp.weaken he) (by simpa using hw)
    (hg'.trans hg) (hd'.weaken hd)

theorem AtDepth.restrict (h : AtDepth S A ε w G d) (hs : ∀ ψ, S' ψ → S ψ) :
    AtDepth S' A ε w G d := by
  obtain ⟨p,hp,hg,hd⟩ := h
  exact ⟨p,hp.restrict hs,hg,hd⟩

theorem AtDepth.change_target (h : AtDepth S A ε w G d) (hδ : ‖A-B‖ ≤ δ) :
    AtDepth S B (ε+δ) w G d := by
  obtain ⟨p,hp,hg,hd⟩ := h
  exact ⟨p,hp.replace hδ,hg,hd⟩

theorem AtDepth.chain (h : AtDepth S A ε w G d) (k : AtDepth S' B δ w G' d')
    (hu : A ∈ unitaryGroup _ ℂ) (hs : ∀ ψ, S ψ → S' (A *ᵥ ψ)) :
    AtDepth S (B*A) (ε+δ) w (G+G') (d+d') := by
  obtain ⟨p,hp,hg,hd⟩ := h
  obtain ⟨q,hq,hg',hd'⟩ := k
  refine ⟨p++q,hp.append hq hu hs,?_,hd.serial hd'⟩
  rw [List.length_append,Nat.cast_add]
  exact add_le_add hg hg'

theorem AtDepth.inverse (h : AtDepth S A ε w G d)
    (hu : A ∈ unitaryGroup _ ℂ) (hs : ∀ ψ, S' ψ → S (Aᴴ *ᵥ ψ)) :
    AtDepth S' Aᴴ ε w G d := by
  obtain ⟨p,hp,hg,hd⟩ := h
  exact ⟨Program.inverse p,hp.inverse hu hs,by simpa using hg,hd.inverse⟩

theorem ImplementsWithin.depth (h : ImplementsWithin S A ε w G) :
    AtDepth S A ε w G ⌊G⌋₊ := by
  obtain ⟨p,hp,hg⟩ := h
  exact ⟨p,hp,hg,(RunsIn.sequential _).weaken (Nat.le_floor hg)⟩

end CoulombDynamics.Execution
