module

public import CoulombDynamics.Execution.Scheduled
public import CoulombDynamics.Execution.Address

/-!
# A circuit constructor and its proofs, as a single value
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model Matrix

variable {n m g w w' d d' l l' r r' : ℕ} {G G' ε δ : ℝ} {A B : Op n m g}
    {S S' : (Config n m g → ℂ) → Prop}

open scoped Matrix.Norms.L2Operator

/-- Keep both the word and its producer as data. The equality in
`walk` ensures that consumers of the stream run this very word. -/
structure Built (S : (Config n m g → ℂ) → Prop) (A : Op n m g)
    (ε : ℝ) (w : ℕ) (G : ℝ) (d l r : ℕ) where
  p : DataProgram n m g w
  clean : Clean (legal n m g (Fin w)) S p A ε
  length : (p.length:ℝ) ≤ G
  depth : RunsIn p d
  printable : Program.Printable r p
  walk : Uniform.Walk l r r p

namespace Built

theorem scheduled (x : Built S A ε w G d l r) : Scheduled S A ε w G d l r :=
  ⟨x.p,x.clean,x.length,x.depth,x.printable,⟨x.walk⟩⟩

def mapTarget (x : Built S A ε w G d l r) (he : A = B) : Built S B ε w G d l r :=
  ⟨x.p,he ▸ x.clean,x.length,x.depth,x.printable,x.walk⟩

def of_program {W : Type} [Fintype W] [DecidableEq W] [Address W]
    (p : Program (Wires n (RecordWires m g) W)) (h : Clean (legal n m g W) S p A ε)
    (hw : Fintype.card W ≤ w) (hc : (p.length:ℝ) ≤ G) (hd : RunsIn p d)
    (hs : Program.Printable r p) (x : Uniform.Walk l r r p) : Built S A ε w G d l r := by
  let j := (Address.number W).toEmbedding.trans (Fin.castLEEmb hw)
  refine ⟨_,h.more j,?_,hd.map _,hs.onWires _,x.onWires _⟩
  rwa [Program.length_onWires]

def mono (h : Built S A ε w G d l r) (he : ε ≤ δ) (hw : w ≤ w')
    (hg : G ≤ G') (hd : d ≤ d') (hl : l ≤ l') (hr : r ≤ r') :
    Built S A δ w' G' d' l' r' := by
  let ⟨p,hp,hg',hd',hs,x⟩ := h
  exact of_program p (hp.weaken he) (by simpa using hw)
    (hg'.trans hg) (hd'.weaken hd) (hs.mono hr) (x.mono hl hr hr)

def identity (S : (Config n m g → ℂ) → Prop) (w l : ℕ) :
    Built S 1 0 w 0 0 l 1 :=
  ⟨[],Clean.nil _ _,by simp,RunsIn.empty,.nil,
    (Uniform.Walk.leaf l (le_refl 0)).mono le_rfl le_rfl (by decide)⟩

def restrict (h : Built S A ε w G d l r) (hs : ∀ ψ, S' ψ → S ψ) :
    Built S' A ε w G d l r := by
  exact ⟨h.p,h.clean.restrict hs,h.length,h.depth,h.printable,h.walk⟩

def change_target (h : Built S A ε w G d l r) (hδ : ‖A-B‖ ≤ δ) :
    Built S B (ε+δ) w G d l r := by
  exact ⟨h.p,h.clean.replace hδ,h.length,h.depth,h.printable,h.walk⟩

def chain (h : Built S A ε w G d l r) (k : Built S' B δ w G' d' l r')
    (hu : A ∈ unitaryGroup _ ℂ) (hs : ∀ ψ, S ψ → S' (A *ᵥ ψ)) :
    Built S (B*A) (ε+δ) w (G+G') (d+d') l (r+r'+1) := by
  let ⟨p,hp,hg,hd,hsrc,x⟩ := h
  let ⟨q,hq,hg',hd',hsrc',y⟩ := k
  refine ⟨p++q,hp.append hq hu hs,?_,hd.serial hd',
    (hsrc.mono (by omega)).append (hsrc'.mono (by omega)),
    (x.append y).mono le_rfl le_rfl (by omega)⟩
  rw [List.length_append,Nat.cast_add]
  exact add_le_add hg hg'

def inverse (h : Built S A ε w G d l r)
    (hu : A ∈ unitaryGroup _ ℂ) (hs : ∀ ψ, S' ψ → S (Aᴴ *ᵥ ψ)) :
    Built S' Aᴴ ε w G d l r := by
  let ⟨p,hp,hg,hd,hsrc,x⟩ := h
  exact ⟨Program.inverse p,hp.inverse hu hs,by simpa using hg,hd.inverse,hsrc.inverse,x.inverse⟩

end Built

end CoulombDynamics.Execution
