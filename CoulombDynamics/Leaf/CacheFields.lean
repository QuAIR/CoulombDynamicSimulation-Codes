module

public import CoulombDynamics.Leaf.Drive

/-!
# Input and output lemmas of the cache

The initial memo is zero. The output exposes the final velocities
and transfer addresses but the original data wires are still
available for copying spins and spectator records.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Leaf.Formula CoulombDynamics.Leaf.Expr
namespace Timer

variable {X : Type*} {D : Type} {q J a b j k w : ℕ} {x : X → Bits D}
  {P : X → Pattern (Position q) J q}

variable {m t u s : ℕ} {U : X → Walk m (Position q)}
  {v : X → Position q → Lattice} {r : X → Reel m} {Y : X → Bits D} {ticket : X → ℕ}

def Vectors {I : Type} (E : X → I → ℤ) (a : ℕ) (v : X → Position q → Lattice) :=
  ∀ j i, Integer E a (fun s => v s j i)

def Vectors.mono {I : Type} {E : X → I → ℤ} (h : Vectors E a v)
    (he : a ≤ b) : Vectors E b v := fun j i => (h j i).mono he

def init {I : Type} {E : X → I → ℤ} (hv : Vectors E a v) (hr : Tape.OnReel E b q r) :
    ∀ j, Integer E (a+b+1) (fun i => Walk.store (v i) (r i) 0 j) := by
  rintro (⟨p,j⟩|⟨l,d⟩|i)
  · exact (hv p j).mono (by omega)
  · cases d
    · exact (hr.shell _ l.isLt).int.mono (by omega)
    · exact (hr.slot _ l.isLt).int.mono (by omega)
  · exact Integer.literal E 0 (by simp)

variable (x P U v r) (z : X → Memo q)

def originals : Bus (finalState x P U v r z) 1 x :=
  fun i => Flag.bit (i:=.inl (.inl i)) (fun _ => rfl)

def velocities : Vectors (finalState x P U v r z) 1
    (fun i => (U i (v i) (r i)).data) :=
  fun p j => Integer.read (finalState x P U v r z) (.inr (.inl (p,j)))

def addresses : Tape.OnReel (finalState x P U v r z) 5 q
    (fun i => (U i (v i) (r i)).address) := by
  constructor
  · intro i hi
    have hh := (Integer.read (finalState x P U v r z)
      (.inr (.inr (.inl (⟨i,hi⟩,false))))).nat
    exact hh.congr (fun _ => Int.toNat_natCast _)
  · intro i hi
    have hh := (Integer.read (finalState x P U v r z)
      (.inr (.inr (.inl (⟨i,hi⟩,true))))).nat
    exact hh.congr (fun _ => Int.toNat_natCast _)

end Timer
end CoulombDynamics.Leaf
