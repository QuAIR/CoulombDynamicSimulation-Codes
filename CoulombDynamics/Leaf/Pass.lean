module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Stream.Circuit
public import CoulombDynamics.Workspace.Cache.Walk

/-!
# Linear passes through the record table

Each certificate bounds the length per record and the rate of the
stream generating the gate list. Composition retains both bounds and
does not assume that a linear-size circuit can be stored in full.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution

structure Pass {D : Type} (n r d : ℕ) (p : Code D) where
  length : p.length ≤ n*r
  walk : Uniform.Walk n r d p

namespace Pass

variable {D S A : Type} {n m r s d t q b w : ℕ} {p u : Code D}

def small (hn : 1 ≤ n) (h : p.length ≤ r) : Pass n (r+1) 0 p :=
  ⟨h.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hn)), .leaf n h⟩

def embed (x : Pass n r d p) (e : D ↪ S) : Pass n r d (Code.onWires e p) :=
  ⟨by rw [Code.length_onWires]; exact x.length, x.walk.embed e⟩

def adjoint (x : Pass n r d p) : Pass n r d (Code.inverse p) :=
  ⟨by rw [Code.length_inverse]; exact x.length, x.walk.adjoint⟩

def mono (x : Pass n r d p) (hn : n ≤ m) (hr : r ≤ s) (hd : d ≤ t) : Pass m s t p :=
  ⟨x.length.trans (Nat.mul_le_mul hn hr),x.walk.mono hn hr hd⟩

def append (x : Pass n r d p) (y : Pass n s t u) :
    Pass n (r+s+1) (max d t+1) (p++u) where
  length := by
    rw [List.length_append]
    apply (Nat.add_le_add x.length y.length).trans
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  walk := x.walk.append y.walk

def addressed [Fintype S] [Address S] {p : Code (((D ⊕ Fin b) ⊕ S) ⊕ A)}
    (x : Pass n r d p) (hn : 1 ≤ n) :
    Pass n (r+2*Fintype.card S+4) (d+2) (Query.addressed p) where
  length := by
    rw [Query.length_addressed]
    apply (Nat.add_le_add x.length (Nat.le_mul_of_pos_left _ hn)).trans
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  walk := Query.addressedWalk x.walk

theorem affine (a b q l : ℕ) :
    Query.gates a b q l = Query.gates a b q 0 + (3*((q+4)+1)*5)*l := by
  unfold Query.gates Layout.segmentGates Layout.unitGates Layout.positionGates Query.stepBound
  ring

theorem gate_bound {a l : ℕ} (hn : 1 ≤ n) (hl : l ≤ n*r) :
    Query.gates a b q l ≤ n*(Query.gates a b q (r+50)+50) := by
  rw [affine,affine a b q (r+50)]
  apply le_trans _ (Nat.mul_le_mul_left n (Nat.le_add_right _ 50))
  rw [Nat.mul_add n, Nat.mul_left_comm n]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hn) (Nat.mul_le_mul_left _
    (hl.trans (Nat.mul_le_mul_left n (Nat.le_add_right _ _))))

def recovered [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
    {p : Code (Query.Cell D A b)} (x : Pass n r d p) (hn : 1 ≤ n) (q : ℕ)
    (hw : Query.width (Fintype.card A) b q ≤ w) :
    Pass n (Query.gates (Fintype.card A) b q (r+50)+50) (d+2*(q+4)+20)
      (Query.circuit p q hw) :=
  ⟨(Query.length_circuit p q hw).trans (gate_bound hn x.length), Query.circuitWalk x.walk q hw⟩

end Pass
end CoulombDynamics.Leaf
