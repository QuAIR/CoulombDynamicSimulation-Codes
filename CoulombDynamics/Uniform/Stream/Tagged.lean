module

public import CoulombDynamics.Uniform.Stream.Erase
public import CoulombDynamics.Execution.Labelled

/-!
# Exact pulse labels on a stream of instructions or gates

Erasing every label restores the stream with its entire control tree.
The compiler, traversal, and bit-width certificates all refer to the
same tagged sequence. At any caller radix and in either direction,
a single access supplies the appropriate label or an idle event.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Execution

variable {W V : Type} {n w v r d : ℕ}

structure Marked (w : ℕ) (s : Stream (Gate W)) where
  code : Stream (Tagged W w)
  decode : code.map Tagged.gate = s
  port : Stream.Port code

namespace Marked

variable {s t : Stream (Gate W)} {p : Program W}

def cast (x : Marked w s) (h : s = t) : Marked w t :=
  ⟨x.code,x.decode.trans h,x.port⟩

def leaf (h : Program.Labelled w p) : Marked w (.leaf p) :=
  ⟨.leaf h.tags,congrArg Stream.leaf h.decode,.leaf _⟩

def mono (x : Marked w s) (h : w ≤ v) : Marked v s :=
  ⟨x.code.map (fun i => i.mono h), Stream.decode_same x.decode _ _ (by intro i; simp),
    x.port.map _⟩

def append (x : Marked w s) (y : Marked w t) : Marked w (s.append t) :=
  ⟨x.code.append y.code,by rw [Stream.map,x.decode,y.decode],x.port.append y.port⟩

def loop {f : Fin n → Stream (Gate W)} (x : ∀ i, Marked w (f i)) :
    Marked w (.loop n f) :=
  ⟨.loop n (fun i => (x i).code),Stream.decode_loop (fun i => (x i).decode),
    Stream.Port.loop (f:=fun i => (x i).code) (fun i => (x i).port)⟩

def onWires (x : Marked w s) (e : W ↪ V) :
    Marked w (s.map (Gate.map e)) :=
  ⟨x.code.map (fun i => i.map e), Stream.decode_pointwise x.decode _ _ _ (by intro i; simp),
    x.port.map _⟩

def reverse (x : Marked w s) : Marked w s.reverse :=
  ⟨x.code.reverse,by rw [← Stream.Port.map_reverse,x.decode],x.port.reverse⟩

def inverse (x : Marked w s) : Marked w (s.reverse.map Gate.inverse) :=
  ⟨x.code.reverse.map Tagged.inverse,
    Stream.decode_pointwise x.reverse.decode _ _ _ (by intro i; simp), x.port.reverse.map _⟩

def atWord (x : Marked w s) {a : List (Gate W)} (h : s.emit = a) :
    Program.Labelled w a :=
  ⟨x.code.emit,by rw [← Stream.emit_map,x.decode,h]⟩

def labelled (y : Walk n r d p) (x : Marked w y.code) :
    Program.Labelled w p := x.atWord y.emit

def walk (y : Walk n r d p) (x : Marked w y.code) :
    Walk n r d (x.labelled y).tags :=
  ⟨x.code,rfl,y.bound.of_map x.decode⟩

def gatePort (x : Marked w s) : Stream.Port s :=
  (x.port.map Tagged.gate).cast x.decode

theorem ask_eq (x : Marked w s) (B : ℕ) (rev : Bool) (j : ℕ) :
    (x.port.ask B rev j).map Tagged.gate =
      Stream.Cursor.dispatch B (if rev then s.reverse else s) j :=
  x.port.project x.decode B j rev

end Marked

structure Annotated (w : ℕ) (s : Stream (Instruction W)) where
  code : Stream (Tagged W w)
  decode : code.map Tagged.op = s
  port : Stream.Port code

namespace Annotated

variable {s t : Stream (Instruction W)} {p : Code W}

def cast (x : Annotated w s) (h : s = t) : Annotated w t :=
  ⟨x.code,x.decode.trans h,x.port⟩

def leaf (h : Code.Labelled w p) : Annotated w (.leaf p) :=
  ⟨.leaf h.tags,congrArg Stream.leaf h.decode,.leaf _⟩

def mono (x : Annotated w s) (h : w ≤ v) : Annotated v s :=
  ⟨x.code.map (fun i => i.mono h), Stream.decode_same x.decode _ _ (by intro i; simp),
    x.port.map _⟩

def append (x : Annotated w s) (y : Annotated w t) : Annotated w (s.append t) :=
  ⟨x.code.append y.code,by rw [Stream.map,x.decode,y.decode],x.port.append y.port⟩

def loop {f : Fin n → Stream (Instruction W)} (x : ∀ i, Annotated w (f i)) :
    Annotated w (.loop n f) :=
  ⟨.loop n (fun i => (x i).code),Stream.decode_loop (fun i => (x i).decode),
    Stream.Port.loop (f:=fun i => (x i).code) (fun i => (x i).port)⟩

def onWires (x : Annotated w s) (e : W ↪ V) :
    Annotated w (s.map (Instruction.map e)) :=
  ⟨x.code.map (fun i => i.map e), Stream.decode_pointwise x.decode _ _ _ (by intro i; simp),
    x.port.map _⟩

def reverse (x : Annotated w s) : Annotated w s.reverse :=
  ⟨x.code.reverse,by rw [← Stream.Port.map_reverse,x.decode],x.port.reverse⟩

def inverse (x : Annotated w s) : Annotated w (s.reverse.map Instruction.inverse) :=
  ⟨x.code.reverse.map Tagged.inverse,
    Stream.decode_pointwise x.reverse.decode _ _ _ (by intro i; simp), x.port.reverse.map _⟩

def atWord (x : Annotated w s) {a : List (Instruction W)} (h : s.emit = a) :
    Code.Labelled w a :=
  ⟨x.code.emit,by rw [← Stream.emit_map,x.decode,h]⟩

def labelled (y : Walk n r d p) (x : Annotated w y.code) :
    Code.Labelled w p := x.atWord y.emit

def walk (y : Walk n r d p) (x : Annotated w y.code) :
    Walk n r d (x.labelled y).tags :=
  ⟨x.code,rfl,y.bound.of_map x.decode⟩

def opPort (x : Annotated w s) : Stream.Port s :=
  (x.port.map Tagged.op).cast x.decode

theorem ask_eq (x : Annotated w s) (B : ℕ) (rev : Bool) (j : ℕ) :
    (x.port.ask B rev j).map Tagged.op =
      Stream.Cursor.dispatch B (if rev then s.reverse else s) j :=
  x.port.project x.decode B j rev

end Annotated

namespace Annotated

variable {s : Stream (Instruction W)}

def control (x : Annotated w s) (b : Bit) : Annotated (w+1) (s.expand (controlGate b)) :=
  ⟨x.code.expand (Tagged.control b),
    Stream.decode_expand x.decode _ _ _ (fun i => i.op_control b),
    Stream.Port.defer fun _ => x.code.expand (Tagged.control b)⟩

def compile (x : Annotated w s) : Marked w (s.map Instruction.gate) :=
  ⟨x.code,(Stream.map_compose x.code Tagged.op Instruction.gate).symm.trans
    (congrArg (Stream.map Instruction.gate) x.decode),x.port⟩

end Annotated
end CoulombDynamics.Uniform
