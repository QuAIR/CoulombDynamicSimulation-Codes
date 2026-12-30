module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Uniform.Stream.Issued
public import CoulombDynamics.Uniform.Stream.Tagged

/-!
# Numerical access at the certified rate of a built circuit

The labelled walk supplies exactly the gates whose numerical and
physical properties are recorded in the underlying certificate.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model Matrix CoulombDynamics.Uniform
open scoped Matrix.Norms.L2Operator

variable {n m g w w' d d' l l' r r' : ℕ} {G G' ε δ : ℝ} {A B : Op n m g}
    {S S' : (Config n m g → ℂ) → Prop}

structure MarkedBuilt (S : (Config n m g → ℂ) → Prop) (A : Op n m g)
    (ε : ℝ) (w : ℕ) (G : ℝ) (d l r : ℕ) where
  base : Built S A ε w G d l r
  marked : Marked r base.walk.code

namespace MarkedBuilt

def issued (x : MarkedBuilt S A ε w G d l r) : Issued S A ε w G d l r :=
  ⟨x.base,x.marked.gatePort⟩

def labelled (x : MarkedBuilt S A ε w G d l r) : Program.Labelled r x.base.p :=
  x.marked.labelled x.base.walk

def walk (x : MarkedBuilt S A ε w G d l r) : Walk l r r x.labelled.tags :=
  x.marked.walk x.base.walk

def port (x : MarkedBuilt S A ε w G d l r) : Stream.Port x.walk.code := x.marked.port


def of_program {W : Type} [Fintype W] [DecidableEq W] [Address W]
    (p : Program (Wires n (RecordWires m g) W)) (h : Clean (legal n m g W) S p A ε)
    (hw : Fintype.card W ≤ w) (hc : (p.length:ℝ) ≤ G) (hd : RunsIn p d)
    (hs : Program.Printable r p) (x : Walk l r r p) (a : Marked r x.code) :
    MarkedBuilt S A ε w G d l r :=
  let j := (Address.number W).toEmbedding.trans (Fin.castLEEmb hw)
  ⟨Built.of_program p h hw hc hd hs x,a.onWires (moreWork n (RecordWires m g) j)⟩

def mono (x : MarkedBuilt S A ε w G d l r) (he : ε ≤ δ) (hw : w ≤ w')
    (hg : G ≤ G') (hd : d ≤ d') (hl : l ≤ l') (hr : r ≤ r') :
    MarkedBuilt S A δ w' G' d' l' r' :=
  let j := (Address.number (Fin w)).toEmbedding.trans (Fin.castLEEmb (show
    Fintype.card (Fin w) ≤ w' by simpa using hw))
  ⟨x.base.mono he hw hg hd hl hr,(x.marked.mono hr).onWires (moreWork n (RecordWires m g) j)⟩

def identity (S : (Config n m g → ℂ) → Prop) (w l : ℕ) :
    MarkedBuilt S 1 0 w 0 0 l 1 := ⟨Built.identity _ _ _,Marked.leaf .nil⟩

def mapTarget (x : MarkedBuilt S A ε w G d l r) (h : A = B) :
    MarkedBuilt S B ε w G d l r := ⟨x.base.mapTarget h,x.marked⟩

def change_target (x : MarkedBuilt S A ε w G d l r) (h : ‖A-B‖ ≤ δ) :
    MarkedBuilt S B (ε+δ) w G d l r := ⟨x.base.change_target h,x.marked⟩

def restrict (x : MarkedBuilt S A ε w G d l r) (h : ∀ ψ, S' ψ → S ψ) :
    MarkedBuilt S' A ε w G d l r := ⟨x.base.restrict h,x.marked⟩

def chain (x : MarkedBuilt S A ε w G d l r) (y : MarkedBuilt S' B δ w G' d' l r')
    (hu : A ∈ unitaryGroup _ ℂ) (hs : ∀ ψ, S ψ → S' (A *ᵥ ψ)) :
    MarkedBuilt S (B*A) (ε+δ) w (G+G') (d+d') l (r+r'+1) :=
  ⟨x.base.chain y.base hu hs,(x.marked.mono (by omega)).append (y.marked.mono (by omega))⟩

def inverse (x : MarkedBuilt S A ε w G d l r)
    (hu : A ∈ unitaryGroup _ ℂ) (hs : ∀ ψ, S' ψ → S (Aᴴ *ᵥ ψ)) :
    MarkedBuilt S' Aᴴ ε w G d l r :=
  ⟨x.base.inverse hu hs,x.marked.inverse⟩

def shared_inverse (x : MarkedBuilt S A ε w G d l r) (y : MarkedBuilt S' B δ w G' d' l r')
    (ha : A ∈ unitaryGroup _ ℂ) (hb : B ∈ unitaryGroup _ ℂ)
    (ha' : ∀ ψ, S ψ → S (Aᴴ *ᵥ ψ)) (hb' : ∀ ψ, S ψ → S (B *ᵥ ψ))
    (hh : ∀ ψ, S ψ → S' ψ) :
    MarkedBuilt S (A * B * Aᴴ) (ε+δ+ε) w (G+G'+G) (d+d'+d) l (r+r'+1+r+1) :=
  ⟨x.base.shared_inverse (y.base.restrict hh) ha hb ha' hb',
    ((x.marked.inverse.mono (by omega)).append (y.marked.mono (by omega))).append
      (x.marked.mono (by omega))⟩

variable {R : ℕ}

def repeatShort (U V : ℕ → Op n m g) (h₀ : U 0 = 1)
    (hu : ∀ i < R, U i ∈ unitaryGroup _ ℂ)
    (hs : ∀ i < R, ∀ ψ, S ψ → S (U i *ᵥ ψ))
    (hv : ∀ i < R, V i * U i = U (i+1))
    (hp : ∀ i < R, MarkedBuilt S (V i) ε w G d l r) :
    MarkedBuilt S (U R) (R*ε) w (R*G) (R*d) l (R*r+1+r+1) :=
  ⟨Built.repeatShort U V h₀ hu hs hv (fun i h => (hp i h).base),
    Marked.loop (n:=R) (f:=fun i => (hp i i.isLt).base.walk.code)
      (fun i => (hp i i.isLt).marked.mono (by omega))⟩

def iterate (U V : ℕ → Op n m g) (h₀ : U 0 = 1)
    (hu : ∀ i < R, U i ∈ unitaryGroup _ ℂ)
    (hs : ∀ i < R, ∀ ψ, S ψ → S (U i *ᵥ ψ))
    (hv : ∀ i < R, V i * U i = U (i+1)) (hn : 1 ≤ n) (hl : R*n ≤ l)
    (hp : ∀ i < R, MarkedBuilt S (V i) ε w G d n r) :
    MarkedBuilt S (U R) (R*ε) w (R*G) (R*d) l (2*r+1) :=
  ⟨Built.iterate U V h₀ hu hs hv hn hl (fun i h => (hp i h).base),
    Marked.loop (n:=R) (f:=fun i => (hp i i.isLt).base.walk.code)
      (fun i => (hp i i.isLt).marked.mono (by omega))⟩

end MarkedBuilt
end CoulombDynamics.Execution
