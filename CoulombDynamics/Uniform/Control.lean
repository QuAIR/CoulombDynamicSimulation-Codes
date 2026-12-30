module

public import CoulombDynamics.Uniform.Stream.Walk
public import CoulombDynamics.Execution.Control

/-!
# Streaming controlled gates and indexed banks
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Stream

open Execution

variable {α ι W : Type} {b d v : ℕ} {s : Stream (Instruction W)}

def control (a : Bit) (s : Stream (Instruction W)) := s.expand (controlGate a)

@[simp] theorem emit_control (a : Bit) (s : Stream (Instruction W)) :
    (s.control a).emit = Code.control a s.emit := emit_expand _ _

theorem Bound.control (h : s.Bound b d v) (a : Bit) :
    (s.control a).Bound (b*5) d v := h.expand _ (length_controlGate a)

def ordered (l : List ι) (f : ι → Stream α) : Stream α :=
  loop l.length (fun i => f (l.get i))

@[simp] theorem emit_ordered (l : List ι) (f : ι → Stream α) :
    (ordered l f).emit = l.flatMap (fun i => (f i).emit) := emit_order _ _

theorem Bound.ordered {f : ι → Stream α} (l : List ι) (h : ∀ i, (f i).Bound b d v) :
    (Stream.ordered l f).Bound b (d+1) (l.length*v+1) :=
  Bound.loop fun _ => h _

/-- Slot i of a reverse traversal uses the complementary address. -/
def down (n : ℕ) (f : Fin n → Stream α) := loop n (fun i => f i.rev)

@[simp] theorem emit_down (n : ℕ) (f : Fin n → Stream α) :
    (down n f).emit = (List.finRange n).reverse.flatMap (fun i => (f i).emit) := by
  rw [down,emit_loop,List.finRange_reverse,List.flatMap_map]

theorem Bound.down {n : ℕ} {f : Fin n → Stream α} (h : ∀ i, (f i).Bound b d v) :
    (Stream.down n f).Bound b (d+1) (n*v+1) :=
  Bound.loop fun _ => h _

end CoulombDynamics.Uniform.Stream

namespace CoulombDynamics.Uniform.Walk

open Execution

def control {n r d : ℕ} {I : Type} {p : Code I} (x : Walk n r d p) (a : Bit) :
    Walk n (r*5) d (Code.control a p) := x.expand _ (length_controlGate a) (by decide)

end CoulombDynamics.Uniform.Walk
