module

public import CoulombDynamics.Uniform.Stream.Transform

/-!
# Gate streams and source instruction streams

Wire relabeling and adjoints preserve the visit count, stack height and
burst length. Compilation maps one instruction to one gate.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Stream

open Execution

variable {U W : Type} {b d v : ℕ} {p : Stream (Gate U)} {q : Stream (Instruction U)}

def inverse (s : Stream (Gate U)) : Stream (Gate U) := s.reverse.map Gate.inverse

def onWires (e : U ↪ W) (s : Stream (Gate U)) : Stream (Gate W) := s.map (Gate.map e)

def compile (s : Stream (Instruction U)) : Stream (Gate U) := s.map Instruction.gate

def adjoint (s : Stream (Instruction U)) : Stream (Instruction U) :=
  s.reverse.map Instruction.inverse

def embed (e : U ↪ W) (s : Stream (Instruction U)) : Stream (Instruction W) :=
  s.map (Instruction.map e)

@[simp] theorem emit_inverse (s : Stream (Gate U)) :
    s.inverse.emit = Program.inverse s.emit := by rw [inverse,emit_map,emit_reverse]; rfl

@[simp] theorem emit_onWires (e : U ↪ W) (s : Stream (Gate U)) :
    (s.onWires e).emit = Program.onWires e s.emit := emit_map _ _

@[simp] theorem emit_compile (s : Stream (Instruction U)) : s.compile.emit = Code.compile s.emit :=
  emit_map _ _

@[simp] theorem emit_adjoint (s : Stream (Instruction U)) :
    s.adjoint.emit = Code.inverse s.emit := by rw [adjoint,emit_map,emit_reverse]; rfl

@[simp] theorem emit_embed (e : U ↪ W) (s : Stream (Instruction U)) :
    (s.embed e).emit = Code.onWires e s.emit := emit_map _ _

theorem Bound.inverse (h : p.Bound b d v) : p.inverse.Bound b d v :=
  h.reverse.map Gate.inverse

theorem Bound.onWires (h : p.Bound b d v) (e : U ↪ W) : (p.onWires e).Bound b d v :=
  h.map _

theorem Bound.compile (h : q.Bound b d v) : q.compile.Bound b d v :=
  h.map _

theorem Bound.adjoint (h : q.Bound b d v) : q.adjoint.Bound b d v :=
  h.reverse.map Instruction.inverse

theorem Bound.embed (h : q.Bound b d v) (e : U ↪ W) : (q.embed e).Bound b d v :=
  h.map _

end CoulombDynamics.Uniform.Stream
