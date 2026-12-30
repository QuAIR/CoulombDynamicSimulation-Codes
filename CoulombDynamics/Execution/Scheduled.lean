module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Execution.Chain
public import CoulombDynamics.Execution.PrintableGates
public import CoulombDynamics.Uniform.Stream.Walk

/-!
# One program for correctness, depth and streamed generation
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model Matrix

variable {n m g w w' d d' l l' r r' : ℕ} {G G' ε δ : ℝ} {A B : Op n m g}
    {S S' : (Config n m g → ℂ) → Prop}

open scoped Matrix.Norms.L2Operator

/-- The stream has at most (l+1)*r nodes, depth at most r, and no
leaf block longer than r instructions. Pulse numerators and denominators
have magnitude at most 2^r. -/
def Scheduled (S : (Config n m g → ℂ) → Prop) (A : Op n m g)
    (ε : ℝ) (w : ℕ) (G : ℝ) (d l r : ℕ) : Prop :=
  ∃ p : DataProgram n m g w, Clean (legal n m g (Fin w)) S p A ε ∧
    (p.length:ℝ) ≤ G ∧ RunsIn p d ∧ Program.Printable r p ∧ Nonempty (Uniform.Walk l r r p)

namespace Scheduled

theorem depth (h : Scheduled S A ε w G d l r) : AtDepth S A ε w G d := by
  obtain ⟨p,hp,hg,hd,_⟩ := h
  exact ⟨p,hp,hg,hd⟩

theorem of_program {W : Type} [Fintype W] [Address W] [DecidableEq W]
    (p : Program (Wires n (RecordWires m g) W)) (h : Clean (legal n m g W) S p A ε)
    (hw : Fintype.card W ≤ w) (hc : (p.length:ℝ) ≤ G) (hd : RunsIn p d)
    (hs : Program.Printable r p) (x : Uniform.Walk l r r p) : Scheduled S A ε w G d l r := by
  let j := (Address.number W).toEmbedding.trans (Fin.castLEEmb hw)
  refine ⟨_,h.more j,?_,hd.map _,hs.onWires _,⟨x.onWires _⟩⟩
  rwa [Program.length_onWires]

theorem mono (h : Scheduled S A ε w G d l r) (he : ε ≤ δ) (hw : w ≤ w')
    (hg : G ≤ G') (hd : d ≤ d') (hl : l ≤ l') (hr : r ≤ r') :
    Scheduled S A δ w' G' d' l' r' := by
  obtain ⟨p,hp,hg',hd',hs,⟨x⟩⟩ := h
  exact of_program p (hp.weaken he) (by simpa using hw)
    (hg'.trans hg) (hd'.weaken hd) (hs.mono hr) (x.mono hl hr hr)

theorem identity (S : (Config n m g → ℂ) → Prop) (w l : ℕ) :
    Scheduled S 1 0 w 0 0 l 1 :=
  ⟨[],Clean.nil _ _,by simp,RunsIn.empty,.nil,
    ⟨(Uniform.Walk.leaf l (le_refl 0)).mono le_rfl le_rfl (by decide)⟩⟩

theorem restrict (h : Scheduled S A ε w G d l r) (hs : ∀ ψ, S' ψ → S ψ) :
    Scheduled S' A ε w G d l r := by
  obtain ⟨p,hp,hg,hd⟩ := h
  exact ⟨p,hp.restrict hs,hg,hd⟩

theorem change_target (h : Scheduled S A ε w G d l r) (hδ : ‖A-B‖ ≤ δ) :
    Scheduled S B (ε+δ) w G d l r := by
  obtain ⟨p,hp,hg,hd⟩ := h
  exact ⟨p,hp.replace hδ,hg,hd⟩

theorem chain (h : Scheduled S A ε w G d l r) (k : Scheduled S' B δ w G' d' l r')
    (hu : A ∈ unitaryGroup _ ℂ) (hs : ∀ ψ, S ψ → S' (A *ᵥ ψ)) :
    Scheduled S (B*A) (ε+δ) w (G+G') (d+d') l (r+r'+1) := by
  obtain ⟨p,hp,hg,hd,hsrc,⟨x⟩⟩ := h
  obtain ⟨q,hq,hg',hd',hsrc',⟨y⟩⟩ := k
  refine ⟨p++q,hp.append hq hu hs,?_,hd.serial hd',
    (hsrc.mono (by omega)).append (hsrc'.mono (by omega)),
    ⟨(x.append y).mono le_rfl le_rfl (by omega)⟩⟩
  rw [List.length_append,Nat.cast_add]
  exact add_le_add hg hg'

theorem inverse (h : Scheduled S A ε w G d l r)
    (hu : A ∈ unitaryGroup _ ℂ) (hs : ∀ ψ, S' ψ → S (Aᴴ *ᵥ ψ)) :
    Scheduled S' Aᴴ ε w G d l r := by
  obtain ⟨p,hp,hg,hd,hsrc,⟨x⟩⟩ := h
  exact ⟨Program.inverse p,hp.inverse hu hs,by simpa using hg,hd.inverse,hsrc.inverse,⟨x.inverse⟩⟩

end Scheduled

end CoulombDynamics.Execution
