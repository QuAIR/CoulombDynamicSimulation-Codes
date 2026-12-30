module

public import CoulombDynamics.Partition.Window
public import CoulombDynamics.Partition.Roster

/-!
# A common physical record table and its interval requests

The table is allowed to include a time offset and a rescaling of time.
The denominator accumulates *only* the successive palette sizes.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open ColorWord Model Execution
open scoped Matrix.Norms.L2Operator Classical

structure System (n m g N w : ℕ) (σ V : Type) where
  pack : Fin n ⊕ σ → V
  decode : V → Bool → Option (Fin n ⊕ σ)
  index : V ↪ Fin (2*N)
  src : σ → Bits (Position w)
  blank : Record m g
  G : Table V (Config n m g)
  decode_pack : ∀ i, ∃ r, decode (pack (.inl i)) r = some (.inl i)
  pack_decode : ∀ v r i, decode v r = some (.inl i) → pack (.inl i) = v
  smooth : Smooth G
  recorded : Recorded (fun i => pack (.inl i)) G

structure Span (V : Type) where
  count : ℕ
  den : ℕ
  positive : 0 < den
  e : Fin count ↪ V

variable {n m g N w S : ℕ} {σ V : Type}

def Span.slots (p : Span V) (N : ℕ) := 2*N / p.den

def Span.nominal (p : Span V) (N : ℕ) : ℝ := N / (p.den : ℝ)

def Span.internal (p : Span V) (N Q : ℕ) : Prop :=
  64 * Q * maxColors Q * p.den ≤ N

namespace System

variable (D : System n m g N w σ V) (p : Span V)

abbrev active (i : Fin n) := D.pack (.inl i) ∈ Set.range p.e
abbrev Data := State D.pack p.e m g

def address (v : V) : ℕ := (D.index v).val

def localTable : Table (Fin p.count) (D.Data p) :=
  fun s t => Subsystem.slice (Subsystem.separate (D.active p) (Record m g)) (fun _ => D.blank)
    (roster p.e p.den D.G s t)

def target (T : ℝ) := path (D.localTable p) T

def encodeAt (hfit : p.count ≤ p.slots N) (hS : p.slots N ≤ S) :
    D.Data p ↪ Bits (Array S w m g) :=
  embedding D.pack D.decode p.e D.address D.src 1 hfit hS p.den m g D.decode_pack

structure Valid (Q P : ℕ) (ξ T : ℝ) : Prop where
  den : p.den ≤ N
  fits : p.count ≤ p.slots N
  load : (p.count : ℝ) ≤ Load.cap Q (p.nominal N)
  bounded : Bounded (p.slots N) P ξ T (roster p.e p.den D.G)

def group : GroupSpec N where
  sites := Fin p.count
  data := D.Data p
  address := p.e.trans D.index
  den := p.den
  den_pos := p.positive
  table := D.localTable p

theorem slots_width : (D.group p).width = p.slots N := rfl

theorem nominal_eq : (D.group p).nominal = p.nominal N := rfl

theorem internal_iff (Q : ℕ) : (D.group p).internal Q ↔ p.internal N Q := Iff.rfl

end System

end CoulombDynamics.Partition.Window
