module

public import CoulombDynamics.Workspace.Borrow.ReadCost

/-!
# Packed metadata from a read-only column

Only the initial zero and the successive differences specify the input
column. No assumption is made on the representation of its unused tail.
In particular, the generating code need not sum the column at each read.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor

open Model Execution CoulombDynamics.Partition
open CoulombDynamics.Uniform (replicaOrder)
open CoulombDynamics.Frame (ScalarSample)

variable {s n w b Q : ℕ} {p : Parameters} {T : ℝ} {table : ℕ → ℕ}

structure Column (d : Fin s → ℕ) (table : ℕ → ℕ) : Prop where
  start : table 0 = 0
  next : ∀ i : Fin s, table (i.val+1) = table i.val + d i

variable {d : Fin s → ℕ}

theorem offset_column (d : Fin s → ℕ) : Column d (Uniform.offset d) :=
  ⟨Uniform.offset_zero _,Uniform.offset_next _⟩

theorem Column.eq (h : Column d table) {i : ℕ} (hi : i ≤ s) : table i = Uniform.offset d i := by
  induction i with
  | zero => rw [h.start,Uniform.offset_zero]
  | succ i ih =>
    have he := Uniform.offset_next d ⟨i,hi⟩
    rw [h.next ⟨i,hi⟩,he,ih (by omega)]

theorem Column.limit (h : Column d table) (hd : (∑ i, d i) ≤ 2^w) : Range s w table := by
  intro i hi
  rw [h.eq hi]
  exact (Uniform.offset_mono d hi).trans ((Uniform.offset_end _).le.trans hd)

theorem Column.test (h : Column d table) (x : ℕ) :
    preceding s table x = preceding s (Uniform.offset d) x := by
  funext j
  unfold preceding
  split
  · rw [h.eq (by assumption)]
  rfl

theorem Column.coord (h : Column d table) (hd : (∑ i, d i) ≤ 2^w) (hs : s ≤ 2^w)
    {j : ℕ} (hj : j ≤ 2^w) :
    output s w table j = coordinates s w (Uniform.offset d) j := by
  rw [output_eq (h.limit hd) hs hj]
  cases j with
  | zero => rfl
  | succ x =>
    have he := (run (h.limit hd) (initial hs (Nat.le_of_succ_le hj))).2.answer
    simp only [coordinates]
    rw [h.eq he,h.test x]

variable (r : ScalarSample p T b)

theorem sizes (h : 2*r.records n ≤ 2^Q) :
    p.sources ≤ 2^Q ∧ Fintype.card r.Replica ≤ 2^Q ∧ (∑ i, r.coarse.copies i) ≤ 2^Q := by
  have hp := sources_le r n
  have he : Fintype.card r.Replica = (∑ i, r.coarse.copies i)+1 := by
    simp [ScalarSample.Replica,Frame.CoarseCharges.Replica]
  rw [ScalarSample.records,Frame.recordCount_eq] at hp h
  omega

def source (table : ℕ → ℕ) (Q : ℕ) (j : Fin (Fintype.card r.Replica)) :=
  restore r.coarse.copies (output p.sources Q table j.val)

theorem source_eq (h : 2*r.records n ≤ 2^Q) (hc : Column r.coarse.copies table)
    (j : Fin (Fintype.card r.Replica)) :
    source r table Q j = (replicaOrder r).symm j := by
  obtain ⟨hs,hN,hd⟩ := sizes r h
  rw [source,hc.coord hd hs (j.isLt.le.trans hN),inverse r hs,restore_indices]

theorem generated (h : 2*r.records n ≤ 2^Q) (hc : Column r.coarse.copies table)
    (src : r.Replica → Bits (Window.Position w)) (a : ℕ) :
    original (consecutive n r.Replica) src (catalog n (replicaOrder r)) a =
      row n (source r table Q) src a ∧
    (∀ j : Fin (Fintype.card r.Replica), ∀ k ≤ Q,
      address p.sources Q table (j.val-1) k ≤ p.sources ∧
      table (address p.sources Q table (j.val-1) k) ≤ 2^Q) ∧
    time Q ≤ constant * (Q+1) ∧ space Q ≤ constant * (Q+1) := by
  obtain ⟨hs,hN,hd⟩ := sizes r h
  refine ⟨original_eq (replicaOrder r) n _ ?_ src a,?_,price Q⟩
  · intro j
    rw [source_eq r h hc,Equiv.apply_symm_apply]
  intro j k hk
  exact readable (hc.limit hd) hs ((Nat.sub_le j.val 1).trans (j.isLt.le.trans hN)) hk

end CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor
