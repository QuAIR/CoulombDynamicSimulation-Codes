module

public import CoulombDynamics.Partition.Layout
public import CoulombDynamics.Partition.LoadGate

/-!
# Reading interval boundaries on each physical row
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Workspace Workspace.Network Execution Natural ColorWord
open scoped Classical

variable {n m g N Q P w S : ℕ} {J V σ : Type}

theorem leaf_word_aux {k : ℕ} (h : 128 ≤ k) : 2^20 * k^5 < 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hp : (k+1)^5 ≤ k^5 * 2 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
      ring_nf
      omega
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ hp).trans_lt (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right ih (by decide))

theorem leaf_word (hQ : 128 ≤ Q) (hw : Q ≤ w) : leafWidth Q < 2^w :=
  (leafWidth_bound (by omega : 4 ≤ Q)).trans_lt
    ((leaf_word_aux hQ).trans_le (Nat.pow_le_pow_right (by decide) hw))

namespace Read

def valid (w : ℕ) : Network (Header w) Unit := bit (.inl ())
def used (w : ℕ) : Network (Header w) Unit := bit (.inr (.inr (.inl ())))
def word (w : ℕ) (j : Fin 5) : WordNet (Header w) w :=
  Network.route (fun i => .inr (.inr (.inr (j,i))))

abbrev offset (w : ℕ) := word w 0
abbrev slots (w : ℕ) := word w 1
abbrev count (w : ℕ) := word w 2
abbrev den (w : ℕ) := word w 3
abbrev address (w : ℕ) := word w 4

def first (w : ℕ) := eqv (offset w) (literal _ w 0)
def last (w : ℕ) := eqv (Natural.sum (offset w) (literal _ w 1)) (slots w)
def big (w Q : ℕ) := (valid w).times (leq (literal _ w (leafWidth Q)) (slots w))
def small (w Q : ℕ) := (valid w).times (less (slots w) (literal _ w (leafWidth Q)))
def root (w Q : ℕ) := (big w Q).times (first w)

@[simp] theorem valid_size (w : ℕ) : (valid w).size = 1 := by simp [valid]
@[simp] theorem used_size (w : ℕ) : (used w).size = 1 := by simp [used]
@[simp] theorem word_size (w : ℕ) (j : Fin 5) : (word w j).size = w := by simp [word]

structure Readout (x : Bits (Header w)) (q L : ℕ) : Prop where
  proper : q < L
  valid : (Read.valid w).run x () = 1
  offset : Reads x (Read.offset w) q
  slots : Reads x (Read.slots w) L

variable {x : Bits (Header w)} {q L : ℕ}

theorem Readout.first (r : Readout x q L) : (Read.first w).run x () = 1 ↔ q = 0 :=
  r.offset.eqv_iff (Reads.fixed _ (by positivity))

theorem Readout.last (r : Readout x q L) : (Read.last w).run x () = 1 ↔ q+1 = L :=
  (r.offset.plus (Reads.fixed _ ((show 1 ≤ L from Nat.zero_lt_of_lt r.proper).trans_lt r.slots.lt))
    ((Nat.succ_le_of_lt r.proper).trans_lt r.slots.lt)).eqv_iff r.slots

theorem Readout.big (r : Readout x q L) (hl : leafWidth Q < 2^w) :
    (Read.big w Q).run x () = 1 ↔ leafWidth Q ≤ L := by
  rw [Read.big,run_times,r.valid,one_mul,(Reads.fixed _ hl).le r.slots]

theorem Readout.small (r : Readout x q L) (hl : leafWidth Q < 2^w) :
    (Read.small w Q).run x () = 1 ↔ L < leafWidth Q := by
  rw [Read.small,run_times,r.valid,one_mul,r.slots.less_iff (Reads.fixed _ hl)]

theorem Readout.root (r : Readout x q L) (hl : leafWidth Q < 2^w) :
    (Read.root w Q).run x () = 1 ↔ leafWidth Q ≤ L ∧ q = 0 := by
  rw [Read.root,run_times,bit_and,r.big hl,r.first]

@[simp] theorem big_zero (w Q : ℕ) : (big w Q).run 0 () = 0 := by
  simp [big,valid]
@[simp] theorem small_zero (w Q : ℕ) : (small w Q).run 0 () = 0 := by
  simp [small,valid]
@[simp] theorem root_zero (w Q : ℕ) : (root w Q).run 0 () = 0 := by
  rw [root,run_times,big_zero,zero_mul]

end Read

namespace Layout

variable (A : Layout N S J V) (D : System n m g N w σ V)

def chosen (j : J) (q : Fin (A.len j)) := if q.val < (A.span j).count then (1:Bit) else 0

def location (j : J) (q : Fin (A.len j)) :=
  if h : q.val < (A.span j).count then D.address ((A.span j).e ⟨q.val,h⟩) else 0

def metadata (j : J) (q : Fin (A.len j)) :=
  header w 1 (A.chosen j q) q.val (A.len j) (A.span j).count (A.span j).den (A.location D j q)

theorem packet_header (x : A.States D) (j : J) (q : Fin (A.len j)) :
    A.packet D j (x j) q ∘ Sum.inl = A.metadata D j q := by
  rw [packet,row,ite_eq_left q.isLt,metadata,chosen,location]
  split <;> rfl

def headers (D : System n m g N w σ V) : Bits (Fin S × Header w) :=
  A.cells.write (A.metadata D)

theorem extract_header (x : A.States D) (i : Fin S) (a : Header w) :
    A.write D x (i,.inl a) = A.headers D (i,a) := by
  rcases A.cells.cases_row i with h|⟨j,q,rfl⟩
  · rw [write,headers,A.cells.write_gap _ h,A.cells.write_gap _ h]
  rw [A.write_row,headers,A.cells.write_row]
  exact congrFun (A.packet_header D x j q) a

theorem readout (hw : 2 * N < 2^w) (j : J) (q : Fin (A.len j)) :
    Read.Readout (A.metadata D j q) q.val (A.len j) := by
  have hl : A.len j < 2^w := ((A.span j).slots_le N).trans_lt hw
  exact ⟨q.isLt,rfl,Reads.of_eq rfl (q.isLt.trans hl),Reads.of_eq rfl hl⟩

end Layout

end CoulombDynamics.Partition.Window