module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Uniform.Stream.Walk
public import CoulombDynamics.Workspace.Angles
public import CoulombDynamics.Workspace.Borrow.Equal

/-!
# Traversals, indexed calls and controlled bursts

The expansion of a loop follows its index order. Reversal reverses
the index as well as the operand. A row pass traverses an address
enumeration, emitting one bounded fragment per row.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Walk

open Execution Workspace

variable {α ι W U : Type} {n r d k : ℕ}

def atBit {p : Code U} (x : Walk n r d p) (i : W) (s : Bit) :
    Walk n (r*5) d (Borrow.atBit i s p) :=
  (x.expand (controlGate s) (length_controlGate s) (by decide)).embed (Borrow.controlWire i)

def each (l : List ι) (p : ι → List α) (x : ∀ i, Walk n r d (p i)) :
    Walk n (l.length*r+1) (d+1) (l.flatMap p) :=
  (loop (f:=fun i : Fin l.length => p (l.get i)) (fun i => x (l.get i))).cast
    (by rw [← List.flatMap_map l.get p,List.map_get_finRange])

def pass (n : ℕ) (l : List ι) (p : ι → List α) (hp : ∀ i, (p i).length ≤ r)
    (hl : l.length ≤ n) : Walk n (r+2) 1 (l.flatMap p) :=
  (rows n (f:=fun i : Fin l.length => p (l.get i)) (fun i => leaf 0 (hp (l.get i))) hl).cast
    (by rw [← List.flatMap_map l.get p,List.map_get_finRange])

def scan [Fintype ι] [Address ι] (n : ℕ) (p : ι → Code W) (hp : ∀ i, (p i).length ≤ r)
    (hn : Fintype.card ι ≤ n) : Walk n (r+2) 1 (sweep p) :=
  pass n (Address.entries _) p hp (by simpa using hn)

def chain {p q : List α} {r' : ℕ} (x : Walk n r d p) (y : Walk n r' d q) :
    Walk n (r+r'+1) (d+1) (p++q) := (x.append y).mono le_rfl le_rfl (by omega)

def surround {p q : Program W} {r' d' : ℕ} (x : Walk n r d p) (y : Walk n r' d' q) :
    Walk n (2*r+r'+2) (max d d'+2) (p++q++Program.inverse p) :=
  ((x.append y).append x.inverse).mono le_rfl (by omega) (by omega)

end CoulombDynamics.Uniform.Walk
