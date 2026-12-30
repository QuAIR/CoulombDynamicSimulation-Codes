module

public import CoulombDynamics.Uniform.Stream
public import CoulombDynamics.Execution.Address

/-!
# Gate lines with absolute wire positions

The program proof uses typed embeddings; a printer needs only numerical
wire positions. The two representations commute with placement and inversion.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Macro

open Execution CoulombDynamics.Uniform

variable {D E α β γ : Type}

structure Line where
  token : Token
  ports : Fin token.width → ℕ

def stamp (f : D → ℕ) (g : Gate D) : Line := ⟨g.token,fun i => f (g.wires i)⟩

def Line.inverse (l : Line) : Line := ⟨l.token.inverse,l.ports⟩

@[simp] theorem Line.twice (l : Line) : l.inverse.inverse = l := by
  rcases l with ⟨⟨n,h,M,u⟩,f⟩
  simp [inverse,Token.inverse]

@[simp] theorem stamp_inverse (f : D → ℕ) (g : Gate D) :
    stamp f g.inverse = (stamp f g).inverse := rfl

theorem stamp_map (e : D ↪ E) (f : E → ℕ) (g : Gate D) :
    stamp f (g.map e) = stamp (f ∘ e) g := rfl

theorem twice_map (x : Stream α) (f : α → β) (g : β → γ) :
    (x.map f).map g = x.map (g ∘ f) := by
  induction x with
  | leaf p => simp [Stream.map]
  | append s t hs ht => rw [Stream.map,Stream.map,Stream.map,hs,ht]
  | loop n k ih => simp only [Stream.map,ih]

theorem map_self (x : Stream α) : x.map id = x := by
  induction x with
  | leaf p => simp [Stream.map]
  | append s t hs ht => rw [Stream.map,hs,ht]
  | loop n k ih => simp only [Stream.map,ih]

theorem commute_reverse (x : Stream α) (f : α → β) :
    (x.map f).reverse = x.reverse.map f := by
  induction x with
  | leaf p => simp [Stream.map,Stream.reverse]
  | append s t hs ht => rw [Stream.map,Stream.reverse,Stream.reverse,Stream.map,hs,ht]
  | loop n k ih => simp only [Stream.map,Stream.reverse,ih]

theorem twice_reverse (x : Stream α) : x.reverse.reverse = x := by
  induction x with
  | leaf p => simp [Stream.reverse]
  | append s t hs ht => rw [Stream.reverse,Stream.reverse,hs,ht]
  | loop n k ih => simp [Stream.reverse,ih]

def adj (x : Stream Line) : Stream Line := x.reverse.map Line.inverse

theorem twice_adj (x : Stream Line) : adj (adj x) = x := by
  rw [adj,adj,commute_reverse,twice_reverse,twice_map,
    show Line.inverse ∘ Line.inverse = id from funext Line.twice,map_self]

theorem stamp_adjoint (x : Stream (Gate D)) (f : D → ℕ) :
    adj (x.map (stamp f)) = (x.reverse.map Gate.inverse).map (stamp f) := by
  rw [adj,commute_reverse,twice_map,twice_map]
  rfl

theorem stamp_on (x : Stream (Gate D)) (e : D ↪ E) (f : E → ℕ) :
    (x.map (Gate.map e)).map (stamp f) = x.map (stamp (f ∘ e)) := by
  rw [twice_map]
  rfl

end CoulombDynamics.Partition.Macro
