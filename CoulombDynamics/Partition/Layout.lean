module

public import CoulombDynamics.Partition.BucketAction
public import CoulombDynamics.Partition.Suballocation
public import CoulombDynamics.Partition.KeyCost

/-!
# A family of requests on one common physical array

The group index is a proof parameter. Neither the compiled program nor
its workspace depends on this index or the addresses in the requests.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord ControlWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

structure Layout (N S : ℕ) (J V : Type) where
  span : J → Span V
  cells : Blocks S (fun j => (span j).slots N)
  fits : ∀ j, (span j).count ≤ (span j).slots N

namespace Layout

variable {n m g N Q P w S : ℕ} {J V σ : Type} (A : Layout N S J V) (D : System n m g N w σ V)

abbrev len (j : J) := (A.span j).slots N

abbrev States := ∀ j, D.Data (A.span j)

abbrev jobs (Q : ℕ) := {j : J // (A.span j).internal N Q}

abbrev Names (Q P : ℕ) := A.jobs Q → InternalName N Q P

abbrev Joint (Q P : ℕ) := A.States D × A.Names Q P

def packet (j : J) (x : D.Data (A.span j)) (q : Fin (A.len j)) : Bits (Row w m g) :=
  row D.pack D.decode (A.span j).e D.address D.src 1 (A.len j) (A.span j).den x q.val

def write (x : A.States D) : Bits (Array S w m g) :=
  A.cells.write (fun j => A.packet D j (x j))

theorem write_row (x : A.States D) (j : J) (q : Fin (A.len j)) (r : Row w m g) :
    A.write D x (A.cells.atRow j q,r) = A.packet D j (x j) q r :=
  A.cells.write_row _ j q r

theorem write_injective : Function.Injective (A.write D) := by
  intro x y h
  funext j
  apply (D.encodeAt _ (A.fits j) le_rfl).injective
  funext i
  exact (A.write_row D x j i.1 i.2).symm.trans
    ((congrFun h (A.cells.atRow j i.1,i.2)).trans (A.write_row D y j i.1 i.2))

def embedding : A.States D ↪ Bits (Array S w m g) :=
  ⟨A.write D, A.write_injective D⟩

def target [Fintype J] (T : ℝ) : Matrix (A.States D) (A.States D) ℂ :=
  Matrix.of fun x y => ∏ j, D.target (A.span j) T (x j) (y j)

def signature (z : A.Names Q P) (j : J) : Bits (Internal N Q P) :=
  if h : (A.span j).internal N Q then ControlWord.key (SeedWires N Q P) (innerCount Q) (z ⟨j,h⟩) else 0

def controls (z : A.Names Q P) : Bits (Fin S × Internal N Q P) :=
  A.cells.write (fun j q => if q.val = 0 then A.signature z j else 0)

theorem controls_head (z : A.Names Q P) (j : J) (r : Internal N Q P) :
    A.controls z (A.cells.head j,r) = A.signature z j r := by
  let q : Fin (A.len j) := ⟨0,A.cells.positive j⟩
  have he : A.cells.head j = A.cells.atRow j q := Fin.ext (Nat.add_zero _).symm
  rw [he,controls,A.cells.write_row,ite_eq_left (show q.val = 0 from rfl)]

theorem controls_injective : Function.Injective (A.controls (Q := Q) (P := P)) := by
  intro x y h
  funext j
  apply (ControlWord.key (SeedWires N Q P) (innerCount Q)).injective
  funext r
  have hs := congrFun h (A.cells.head j.val,r)
  rwa [A.controls_head,A.controls_head,signature,signature,
    dite_eq_left j.property,dite_eq_left j.property] at hs

structure Valid (Q P W : ℕ) (ξ T : ℝ) : Prop where
  proper : ∀ j, D.Valid (A.span j) Q P ξ T
  size : ∀ j, A.len j ≤ W

end Layout

end CoulombDynamics.Partition.Window
