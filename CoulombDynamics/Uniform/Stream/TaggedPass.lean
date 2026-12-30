module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Uniform.Stream.Tagged
public import CoulombDynamics.Uniform.Stream.Pass

/-!
# Labelled row passes

The P-th call reads only the description of row P. In particular
the loop stores no second list of all row descriptions.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Execution Workspace

variable {ι W U : Type} {w n r d : ℕ}

namespace Annotated

variable {p : Code U} {s t : Stream (Instruction U)}

def each (l : List ι) (f : ι → Code U) (x : ∀ i, Walk n r d (f i))
    (a : ∀ i, Annotated w (x i).code) :
    Annotated w (Walk.each l f x).code :=
  loop (n:=l.length) (f:=fun i => (x (l.get i)).code) (fun i => a (l.get i))

def pass (n : ℕ) (l : List ι) (f : ι → Code U) (hf : ∀ i, (f i).length ≤ r)
    (hl : l.length ≤ n) (a : ∀ i, Code.Labelled w (f i)) :
    Annotated w (Walk.pass n l f hf hl).code :=
  loop (n:=l.length) (f:=fun i => .leaf (f (l.get i))) (fun i => leaf (a (l.get i)))

def surround (x : Annotated w s) (y : Annotated w t) :
    Annotated w ((s.append t).append (s.reverse.map Instruction.inverse)) :=
  (x.append y).append x.inverse

def scan [Fintype ι] [Address ι] (n : ℕ) (f : ι → Code U) (hf : ∀ i, (f i).length ≤ r)
    (hn : Fintype.card ι ≤ n) (a : ∀ i, Code.Labelled w (f i)) :
    Annotated w (Walk.scan n f hf hn).code :=
  pass n (Address.entries _) f hf (by simpa using hn) a

def atBit (x : Walk n r d p) (a : Annotated w x.code) (i : W) (b : Bit) :
    Annotated (w+1) (x.atBit i b).code := (a.control b).onWires (Borrow.controlWire i)

def embed (x : Annotated w s) (e : U ↪ W) :
    Annotated w (s.map (Instruction.map e)) := x.onWires e

def adjoint (x : Annotated w s) : Annotated w (s.reverse.map Instruction.inverse) := x.inverse

end Annotated

namespace Marked

variable {p : Program U} {s t : Stream (Gate U)}

def each (l : List ι) (f : ι → Program U) (x : ∀ i, Walk n r d (f i))
    (a : ∀ i, Marked w (x i).code) :
    Marked w (Walk.each l f x).code :=
  loop (n:=l.length) (f:=fun i => (x (l.get i)).code) (fun i => a (l.get i))

def pass (n : ℕ) (l : List ι) (f : ι → Program U) (hf : ∀ i, (f i).length ≤ r)
    (hl : l.length ≤ n) (a : ∀ i, Program.Labelled w (f i)) :
    Marked w (Walk.pass n l f hf hl).code :=
  loop (n:=l.length) (f:=fun i => .leaf (f (l.get i))) (fun i => leaf (a (l.get i)))

def surround (x : Marked w s) (y : Marked w t) :
    Marked w ((s.append t).append (s.reverse.map Gate.inverse)) :=
  (x.append y).append x.inverse

end Marked

end CoulombDynamics.Uniform
