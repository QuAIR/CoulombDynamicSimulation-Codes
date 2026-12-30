module

public import CoulombDynamics.Uniform.Stream.Mapped

/-!
# Pointwise access to a structured gate stream

An implementation needs one function of three integers (the direction
is one bit). The stream itself occurs only in its specification. A
concatenation or indexed loop calls at most one child for a request.
The caller can supply a numerical driver in place of any subtree.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream

open Execution Cursor

variable {α β : Type} {s t : Stream α} {n : ℕ}

structure Port (s : Stream α) where
  ask : ℕ → Bool → ℕ → Dispatch α
  correct : ∀ B rev j, ask B rev j = dispatch B (if rev then s.reverse else s) j

namespace Port

def read (x : Port s) (B : ℕ) := x.ask B false
def back (x : Port s) (B : ℕ) := x.ask B true

theorem read_eq (x : Port s) (B : ℕ) : x.read B = dispatch B s :=
  funext (x.correct B false)

theorem back_eq (x : Port s) (B : ℕ) : x.back B = dispatch B s.reverse :=
  funext (x.correct B true)

def localPort (s : Stream α) : Port s where
  ask B rev := dispatch B (if rev then s.reverse else s)
  correct _ _ _ := rfl

/-- Delay construction of a sibling until the cursor actually descends into it. -/
def defer (f : Unit → Stream α) : Port (f ()) where
  ask B rev k := dispatch B (if rev then (f ()).reverse else f ()) k
  correct _ _ _ := rfl

def leaf (p : List α) : Port (.leaf p) := localPort _

def chain (B : ℕ) (left right : ℕ → Dispatch α) (k : ℕ) : Dispatch α :=
  if k = 0 then close else
  let i := k%B-1
  let j := k/B
  if i = 0 then descend B i j (fun _ => left j)
  else if i = 1 then descend B i j (fun _ => right j)
  else close

def append (x : Port s) (y : Port t) : Port (.append s t) where
  ask B rev := if rev then chain B (y.back B) (x.back B) else chain B (x.read B) (y.read B)
  correct B rev j := by
    cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,read_eq,back_eq,Stream.reverse]
    all_goals rfl

def repeatAt (B n : ℕ) (child : Fin n → ℕ → Dispatch α) (k : ℕ) : Dispatch α :=
  if k = 0 then close else
  let i := k%B-1
  let j := k/B
  if h : i < n then descend B i j (fun _ => child ⟨i,h⟩ j) else close

def loop {f : Fin n → Stream α} (x : ∀ i, Port (f i)) : Port (.loop n f) where
  ask B rev := if rev then repeatAt B n (fun i => (x i.rev).back B)
                     else repeatAt B n (fun i => (x i).read B)
  correct B rev j := by
    cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,read_eq,back_eq,Stream.reverse]
    all_goals rfl

theorem map_reverse (s : Stream α) (f : α → β) :
    (s.map f).reverse = s.reverse.map f := by
  induction s with
  | leaf p => simp [Stream.map,Stream.reverse]
  | append s t hs ht => rw [Stream.map,Stream.reverse,Stream.reverse,Stream.map,hs,ht]
  | loop n a ih => simp only [Stream.map,Stream.reverse,ih]

theorem reverse_reverse (s : Stream α) : s.reverse.reverse = s := by
  induction s with
  | leaf => simp [Stream.reverse]
  | append s t hs ht => rw [Stream.reverse,Stream.reverse,hs,ht]
  | loop n a ih => simp [Stream.reverse,ih]

def reverse (x : Port s) : Port s.reverse where
  ask B rev := x.ask B (!rev)
  correct B rev j := by
    rw [x.correct]
    cases rev <;> simp [reverse_reverse]

def map (x : Port s) (f : α → β) : Port (s.map f) where
  ask B rev j := (x.ask B rev j).map f
  correct B rev j := by
    rw [x.correct]
    cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_reverse,dispatch_map]

def cast (x : Port s) (he : s = t) : Port t where
  ask := x.ask
  correct B rev j := by rw [← he,x.correct]

def onWires {U W : Type} {p : Stream (Gate U)} (x : Port p) (e : U ↪ W) :
    Port (p.map (Gate.map e)) := x.map _

def inverse {W : Type} {p : Stream (Gate W)} (x : Port p) :
    Port (p.reverse.map Gate.inverse) := x.reverse.map _

def surround {W : Type} {p q : Stream (Gate W)} (x : Port p) (y : Port q) :
    Port ((p.append q).append (p.reverse.map Gate.inverse)) := (x.append y).append x.inverse

end Port
end CoulombDynamics.Uniform.Stream
