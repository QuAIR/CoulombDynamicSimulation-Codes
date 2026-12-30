module

public import CoulombDynamics.Execution.Code

/-!
# Nested streams of local instructions

There is no primitive for indexing a stored global gate list. A loop
specifies one body as a function of the current index. Its expansion
to a list is used only to state the meaning of the stream.
-/

@[expose] public section
namespace CoulombDynamics.Uniform

inductive Stream (α : Type) where
  | leaf (p : List α)
  | append (s t : Stream α)
  | loop (n : ℕ) (f : Fin n → Stream α)

namespace Stream

variable {α β ι : Type} {n : ℕ}

def emit : Stream α → List α
  | .leaf p => p
  | .append s t => s.emit ++ t.emit
  | .loop n f => (List.finRange n).flatMap fun i => (f i).emit

def «repeat» (n : ℕ) (s : Stream α) := loop n (fun _ => s)

def reverse : Stream α → Stream α
  | .leaf p => leaf p.reverse
  | .append s t => append t.reverse s.reverse
  | .loop n f => loop n (fun i => (f i.rev).reverse)

def map (g : α → β) : Stream α → Stream β
  | .leaf p => leaf (p.map g)
  | .append s t => append (s.map g) (t.map g)
  | .loop n f => loop n (fun i => (f i).map g)

def expand (g : α → List β) : Stream α → Stream β
  | .leaf p => leaf (p.flatMap g)
  | .append s t => append (s.expand g) (t.expand g)
  | .loop n f => loop n (fun i => (f i).expand g)

@[simp] theorem emit_leaf (p : List α) : (leaf p).emit = p := rfl

@[simp] theorem emit_append (s t : Stream α) : (append s t).emit = s.emit ++ t.emit := rfl

@[simp] theorem emit_loop (n : ℕ) (f : Fin n → Stream α) :
    (loop n f).emit = (List.finRange n).flatMap (fun i => (f i).emit) := rfl

theorem emit_repeat (n : ℕ) (s : Stream α) :
    (s.repeat n).emit = (List.replicate n s.emit).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold «repeat» at *
    rw [emit_loop,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
      List.replicate_succ,List.flatten_cons,← ih]
    rfl

@[simp] theorem emit_reverse (s : Stream α) : s.reverse.emit = s.emit.reverse := by
  induction s with
  | leaf => rfl
  | append _ _ hs ht => rw [reverse,emit_append,emit_append,List.reverse_append,hs,ht]
  | loop n f ih =>
    rw [reverse,emit_loop,emit_loop,List.reverse_flatMap,List.finRange_reverse,List.flatMap_map]
    exact List.flatMap_congr (fun i _ => ih i.rev)

@[simp] theorem emit_map (g : α → β) (s : Stream α) : (s.map g).emit = s.emit.map g := by
  induction s with
  | leaf => rfl
  | append _ _ hs ht => rw [map,emit_append,emit_append,List.map_append,hs,ht]
  | loop n f ih =>
    rw [map,emit_loop,emit_loop,List.map_flatMap]
    exact List.flatMap_congr (fun i _ => ih i)

@[simp] theorem emit_expand (g : α → List β) (s : Stream α) :
    (s.expand g).emit = s.emit.flatMap g := by
  induction s with
  | leaf => rfl
  | append _ _ hs ht => rw [expand,emit_append,emit_append,List.flatMap_append,hs,ht]
  | loop n f ih =>
    rw [expand,emit_loop,emit_loop,List.flatMap_assoc]
    exact List.flatMap_congr (fun i _ => ih i)

theorem emit_order (l : List ι) (f : ι → Stream α) :
    (loop l.length (fun i => f (l.get i))).emit = l.flatMap (fun a => (f a).emit) := by
  rw [emit_loop,← List.flatMap_map l.get (fun a => (f a).emit),List.map_get_finRange]

end Stream
end CoulombDynamics.Uniform
