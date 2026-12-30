module

public import CoulombDynamics.Partition.Distributed
public import CoulombDynamics.Partition.PackedPrefix
public import CoulombDynamics.Partition.Interval

/-!
# Booking whole intervals by an inclusive sum and a global admission test
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Workspace Workspace.Network Workspace.Routing Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

def awake (N Q P w : ℕ) : Network (Input N Q P w) Unit :=
  ((headerPort N Q P w).thenNet (Read.big w Q)).times
    ((keyPort N Q P w).thenNet (ControlWord.active (SeedWires N Q P) (innerCount Q)))

def charge (N Q P w : ℕ) : Network (Input N Q P w) (Fin w) :=
  let e := headerPort N Q P w
  mux ((awake N Q P w).times (e.thenNet (Read.first w)))
    (e.thenNet (Read.slots w)) (Natural.literal _ w 0)

def markless (w : ℕ) : Network (Fin w) (Segment.Marked (Fin w)) :=
  (fixed _ 0).fork (Network.route id)

variable [NeZero S]

def tally (N Q P w : ℕ) (hn : S ≤ 2^k) :=
  (rows (Fin S) (charge N Q P w)).thenNet (Parallel.scan (Network.add w) Segment.add_assoc hn)

def total (w : ℕ) (hn : S ≤ 2^k) :=
  (rows (Fin S) (markless w)).thenNet (backward (Fin w) hn)

def ledger (N Q P w : ℕ) (hn : S ≤ 2^k) :=
  let p := tally N Q P w hn
  zip p (p.thenNet (total w hn))

variable (hn : S ≤ 2^k)

theorem total_at (x : Bits (Block S (Fin w))) (i : Fin S) :
    get ((total w hn).run x) i = get x ⟨S-1,by have := NeZero.pos S; omega⟩ := by
  let a : Fin S := ⟨S-1,by have := NeZero.pos S; omega⟩
  have hi : i ≤ a := by simp only [a, Fin.le_def]; omega
  rw [total,run_thenNet,backward_at hn _ hi]
  · rfl
  · left
    change S-1+1=S
    omega
  intro j _ _
  exact zero_ne_one

theorem tally_at (x : Bits (Block S (Input N Q P w))) (u : ℕ → ℕ)
    (hu : ∀ i : Fin S, (charge N Q P w).run (get x i) = digits w (u i.val)) (i : Fin S) :
    get ((tally N Q P w hn).run x) i = digits w (∑ j ∈ Finset.range (i.val+1), u j) := by
  let y := fun j : Fin S => (charge N Q P w).run (get x j)
  change inclusive (joint (Network.add w)) y i = _
  rcases i with ⟨i,hi⟩
  induction i with
  | zero =>
    cases S with
    | zero => omega
    | succ s =>
      rw [show inclusive (joint (Network.add w)) y ⟨0,hi⟩ = y ⟨0,hi⟩ from rfl]
      simpa [y] using hu ⟨0,hi⟩
  | succ i ih =>
    rw [Segment.next Segment.add_assoc y hi,ih (by omega),
      show y ⟨i+1,hi⟩ = digits w (u (i+1)) from hu _,
      Segment.add_digits, ← Finset.sum_range_succ]

variable (A : Layout N S J V) (D : System n m g N w σ V) (z : A.Names Q P)

omit [NeZero S] in
def cardAt (j : J) (q : Fin (A.len j)) := Sum.elim (A.metadata D j q) (A.signature z j)

omit [NeZero S] in
structure Labeled (x : Bits (Block S (Input N Q P w))) : Prop where
  row : ∀ j q, get x (A.cells.atRow j q) = cardAt A D z j q
  gap : ∀ i, A.cells.gap i → (headerPort N Q P w).run (get x i) = 0

theorem distributed_labeled (hw : 2*N < 2^w) :
    Labeled A D z ((distributed N Q P w hn).run (A.given D z)) where
  row := distributed_row hn A D z hw
  gap i h := (distributed_header hn _ i).trans (get_gap A D z h)

omit [NeZero S] in
theorem awake_iff (hw : 2*N < 2^w) (hl : leafWidth Q < 2^w) (j : J) (q : Fin (A.len j)) :
    (awake N Q P w).run (cardAt A D z j q) () = 1 ↔ A.awake z j := by
  rw [awake,run_times,bit_and,run_thenNet,run_thenNet,cardAt,headerPort,keyPort,run_left,run_right,
    (A.readout D hw j q).big hl, ← (A.span j).large_iff N Q,Layout.awake]
  by_cases h : (A.span j).internal N Q
  · rw [signature_key A z j h,active_iff,(key_parts _).2.2]
  exact iff_of_false (fun he => h he.1) (fun he => h he.1)

omit [NeZero S] in
theorem awake_off {x : Bits (Input N Q P w)} (h : (headerPort N Q P w).run x = 0) :
    (awake N Q P w).run x () ≠ 1 := by
  rw [awake,run_times,run_thenNet,h,Read.big_zero,zero_mul]
  exact zero_ne_one

variable [Fintype J] {x : Bits (Block S (Input N Q P w))}

omit [NeZero S] in
theorem charge_at (hx : Labeled A D z x) (hw : 2*N < 2^w) (hl : leafWidth Q < 2^w)
    (i : Fin S) : (charge N Q P w).run (get x i) = digits w (A.cells.debit (A.bill z) i.val) := by
  simp only [charge,run_mux,run_times,bit_and,run_thenNet]
  rcases A.cells.cases_row i with h|⟨j,q,rfl⟩
  · rw [ite_eq_right (fun he => awake_off (hx.gap i h) he.1), A.cells.debit_gap _ h]
    rfl
  simp only [hx.row,awake_iff A D z hw hl, A.cells.debit_row,
    show (headerPort N Q P w).run (cardAt A D z j q) = A.metadata D j q from rfl,
    (A.readout D hw j q).first,(A.readout D hw j q).slots.eq,Layout.bill]
  split_ifs <;> first | rfl | tauto

theorem ledger_at (hx : Labeled A D z x) (hw : 2*N < 2^w) (hl : leafWidth Q < 2^w)
    (j : J) (q : Fin (A.len j)) :
    get ((ledger N Q P w hn).run x) (A.cells.atRow j q) =
      Sum.elim (digits w (A.cells.base (A.bill z) j + A.bill z j))
        (digits w (∑ k, A.bill z k)) := by
  have ht := tally_at hn x _ (charge_at A D z hx hw hl)
  rw [ledger,get_zip,run_thenNet,total_at,ht,ht,A.cells.debit_sum,A.cells.debit_sum,
    A.cells.before_inside _ (A.cells.row_inside j q)]
  have h : S - 1 + 1 = S := by have := NeZero.pos S; omega
  simp only [h,A.cells.before_all]

end CoulombDynamics.Partition.Window.Dispatch
