module

public import CoulombDynamics.Uniform.Stream.Tagged
public import CoulombDynamics.Uniform.Control

/-!
# Labelled instruction streams with explicit cost bounds

The tag width can change independently of the rate and tree depth.
All operations preserve the same control tree on the two sides.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open Execution

structure TagWalk {D : Type} (n r d w : ℕ) (p : Code D) where
  walk : Uniform.Walk n r d p
  annotated : Uniform.Annotated w walk.code

namespace TagWalk

variable {D A : Type} {n r d w n' r' d' w' : ℕ} {p q : Code D}

def leaf (n : ℕ) (hp : p.length ≤ r) (h : Code.Labelled w p) :
    TagWalk n (r+1) 0 w p := ⟨.leaf n hp,.leaf h⟩

def mono (x : TagWalk n r d w p) (hn : n ≤ n') (hr : r ≤ r') (hd : d ≤ d') :
    TagWalk n' r' d' w p :=
  ⟨x.walk.mono hn hr hd,x.annotated⟩

def widen (x : TagWalk n r d w p) (h : w ≤ w') : TagWalk n r d w' p :=
  ⟨x.walk,x.annotated.mono h⟩

def cast (x : TagWalk n r d w p) (h : p = q) : TagWalk n r d w q :=
  ⟨x.walk.cast h,x.annotated⟩

def append (x : TagWalk n r d w p) (y : TagWalk n r' d' w q) :
    TagWalk n (r+r'+1) (max d d'+1) w (p++q) :=
  ⟨x.walk.append y.walk,x.annotated.append y.annotated⟩

def adjoint (x : TagWalk n r d w p) : TagWalk n r d w (Code.inverse p) :=
  ⟨x.walk.adjoint,x.annotated.inverse⟩

def embed (x : TagWalk n r d w p) (e : D ↪ A) :
    TagWalk n r d w (Code.onWires e p) :=
  ⟨x.walk.embed e,x.annotated.onWires e⟩

def control (x : TagWalk n r d w p) (a : Bit) : TagWalk n (r*5) d (w+1) (Code.control a p) :=
  ⟨x.walk.control a,x.annotated.control a⟩

theorem printable (x : TagWalk n r d w p) : Code.Printable w p :=
  (x.annotated.labelled x.walk).printable

end TagWalk
end CoulombDynamics.Leaf
