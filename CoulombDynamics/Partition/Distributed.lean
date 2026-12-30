module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Dispatch
public import CoulombDynamics.Partition.Broadcast
public import CoulombDynamics.Partition.ReadHeader

/-!
# Distribution of a coherent key to all rows of its block
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Workspace Workspace.Network Workspace.Routing Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

section

variable {A B : Type} [Fintype A] [Address A] [DecidableEq A] [Fintype B] [Address B] [DecidableEq B]

def left (A B : Type) [Fintype A] [Address A] [DecidableEq A] [Fintype B] [Address B] [DecidableEq B] :
    Network (A ⊕ B) A := Network.route Sum.inl

def right (A B : Type) [Fintype A] [Address A] [DecidableEq A] [Fintype B] [Address B] [DecidableEq B] :
    Network (A ⊕ B) B := Network.route Sum.inr

@[simp] theorem run_left (x : Bits A) (y : Bits B) :
    (left A B).run (Sum.elim x y) = x := rfl

@[simp] theorem run_right (x : Bits A) (y : Bits B) :
    (right A B).run (Sum.elim x y) = y := rfl

@[simp] theorem size_left : (left A B).size = Fintype.card A := Network.size_route _
@[simp] theorem size_right : (right A B).size = Fintype.card B := Network.size_route _

end

abbrev headerPort (N Q P w : ℕ) := left (Header w) (Internal N Q P)
abbrev keyPort (N Q P w : ℕ) := right (Header w) (Internal N Q P)

def beacon (N Q P w : ℕ) :=
  ((headerPort N Q P w).thenNet (Read.first w)).fork (keyPort N Q P w)

variable [NeZero S] (hn : S ≤ 2^k)

def castKeys (N Q P w : ℕ) (hn : S ≤ 2^k) :=
  (rows (Fin S) (beacon N Q P w)).thenNet (forward (Internal N Q P) hn)

/-- The raw key is meaningful at a block head. All rows receive that key. -/
def distributed (N Q P w : ℕ) (hn : S ≤ 2^k) :=
  zip (rows (Fin S) (headerPort N Q P w)) (castKeys N Q P w hn)

variable (A : Layout N S J V) (D : System n m g N w σ V) (z : A.Names Q P)

omit [NeZero S] in
theorem get_header (j : J) (q : Fin (A.len j)) :
    (headerPort N Q P w).run (get (A.given D z) (A.cells.atRow j q)) =
      A.metadata D j q := by
  funext a
  exact A.cells.write_row (A.metadata D) j q a

omit [NeZero S] in
theorem get_gap {i : Fin S} (h : A.cells.gap i) :
    (headerPort N Q P w).run (get (A.given D z) i) = 0 := by
  funext a
  exact A.cells.write_gap (A.metadata D) h a

omit [NeZero S] in
theorem get_head (j : J) :
    (keyPort N Q P w).run (get (A.given D z) (A.cells.head j)) = A.signature z j := by
  funext r
  exact A.controls_head z j r

omit [NeZero S] in
theorem beacon_mark (hw : 2*N < 2^w) (j : J) (q : Fin (A.len j)) :
    Segment.mark (get ((rows (Fin S) (beacon N Q P w)).run (A.given D z))
      (A.cells.atRow j q)) = 1 ↔ q.val = 0 := by
  change (Read.first w).run ((headerPort N Q P w).run
    (get (A.given D z) (A.cells.atRow j q))) () = 1 ↔ _
  rw [get_header]
  exact (A.readout D hw j q).first

include hn in
theorem castKeys_row (hw : 2*N < 2^w) (j : J) (q : Fin (A.len j)) :
    get ((castKeys N Q P w hn).run (A.given D z)) (A.cells.atRow j q) = A.signature z j := by
  have h := A.cells.between (A.cells.row_inside j q)
  rw [castKeys,run_thenNet,forward_at hn _ h.1]
  · exact get_head A D z j
  · right
    have he : A.cells.head j = A.cells.atRow j ⟨0,A.cells.positive j⟩ :=
      Fin.ext (Nat.add_zero _).symm
    rw [he]
    exact (beacon_mark A D z hw _ _).mpr rfl
  intro i hi hj
  obtain ⟨u,rfl⟩ := A.cells.row_exists (A.cells.inside_of_between hi.le (hj.trans h.2))
  rw [ne_eq,beacon_mark A D z hw]
  change A.cells.start j < A.cells.start j + u.val at hi
  omega

theorem distributed_row (hw : 2*N < 2^w) (j : J) (q : Fin (A.len j)) :
    get ((distributed N Q P w hn).run (A.given D z)) (A.cells.atRow j q) =
      Sum.elim (A.metadata D j q) (A.signature z j) := by
  rw [distributed,get_zip,castKeys_row hn A D z hw]
  exact congrArg (fun y => Sum.elim y (A.signature z j)) (get_header A D z j q)

theorem distributed_header (x : Bits (Block S (Input N Q P w))) (i : Fin S) :
    (headerPort N Q P w).run (get ((distributed N Q P w hn).run x) i) =
      (headerPort N Q P w).run (get x i) := by
  rw [distributed,get_zip]
  rfl

omit [NeZero S] in
theorem signature_key (j : J) (h : (A.span j).internal N Q) :
    A.signature z j = key (SeedWires N Q P) (innerCount Q) (A.atGroup z j) := by
  rw [Layout.signature,dite_eq_left h,Layout.atGroup,dite_eq_left h]

end CoulombDynamics.Partition.Window.Dispatch
