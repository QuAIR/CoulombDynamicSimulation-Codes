module

public import CoulombDynamics.Partition.Ticket

/-!
# Active interpolation labels and exact ticket arithmetic
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Workspace Workspace.Network Workspace.Routing Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

def book (N Q P w : ℕ) := (source N Q P w).thenNet (headerPort N Q P w)

def wordAt (N Q P w : ℕ) (a : Fin 5) := (book N Q P w).thenNet (Read.word w a)

def onTag (N Q P w : ℕ) := (source N Q P w).thenNet (awake N Q P w)

def admitted (N Q P w R : ℕ) :=
  (leq (volume N Q P w) (Natural.literal _ w R)).times (onTag N Q P w)

def fanout (N Q P w : ℕ) := (source N Q P w).thenNet (rangeWord N Q P w)

def pigment (N Q P w : ℕ) := (source N Q P w).thenNet (dye N Q P w)

def newDen (N Q P w : ℕ) := product (wordAt N Q P w 3) (fanout N Q P w)

def realLabel (N Q P w : ℕ) := less (Natural.literal _ w 0) (fanout N Q P w)

theorem admitted_off {y : Bits (Ticket N Q P w)} (hb : (book N Q P w).run y = 0) :
    (admitted N Q P w R).run y () ≠ 1 := by
  rw [admitted,run_times,ne_eq,bit_and]
  exact fun e => awake_off (x := (source N Q P w).run y) hb e.2

namespace Ready

variable [NeZero Q] [Fintype J]
  {A : Layout N S J V} {D : System n m g N w σ V} {z : A.Names Q P}
  {h : Widths N Q w} {j : J} {q : Fin (A.len j)} {y : Bits (Ticket N Q P w)}
  (u : Ready A D z h j q y)

include u

theorem header : (book N Q P w).run y = A.metadata D j q := by
  rw [book,run_thenNet,u.entry]
  rfl

theorem offset : Reads y (wordAt N Q P w 0) q.val := by
  rw [Reads,wordAt,run_thenNet,u.header]
  exact (A.readout D h.capacity j q).offset

theorem slots : Reads y (wordAt N Q P w 1) (A.len j) := by
  rw [Reads,wordAt,run_thenNet,u.header]
  exact (A.readout D h.capacity j q).slots

theorem used : ((book N Q P w).thenNet (Read.used w)).run y () = 1 ↔ q.val < (A.span j).count := by
  rw [run_thenNet,u.header,used_iff]

theorem admitted_iff (hs : S < 2^w) (hr : R < 2^w) :
    (admitted N Q P w R).run y () = 1 ↔ A.good z R ∧ A.awake z j := by
  have ht := Reads.of_eq u.sum ((A.total_le z).trans_lt hs)
  rw [admitted,run_times,bit_and,ht.le (Reads.fixed y hr),onTag,run_thenNet,
    u.entry,awake_iff A D z h.capacity h.leaves]
  rfl

theorem fan_read (hj : (A.span j).internal N Q) (hg : genuine (A.atGroup z j)) :
    Reads y (fanout N Q P w) (fan (A.atGroup z j)) := by
  apply Reads.of_eq _ ((fan_high h.four _ hg).trans_lt h.colors)
  rw [fanout,run_thenNet,u.entry,rangeWord,run_thenNet,cardAt,keyPort,run_right,
    signature_key A z j hj,lookup_genuine _ hg]

theorem realLabel_iff (hj : (A.span j).internal N Q) :
    (realLabel N Q P w).run y () = 1 ↔ genuine (A.atGroup z j) := by
  let e := Reads.fixed y (show 0 < 2^w by positivity)
  by_cases hg : genuine (A.atGroup z j)
  · rw [realLabel,e.less_iff (u.fan_read hj hg)]
    exact iff_of_true (NeZero.pos _) hg
  have hf : Reads y (fanout N Q P w) 0 := by
    refine Reads.of_eq ?_ (by positivity)
    rw [fanout,run_thenNet,u.entry,rangeWord,run_thenNet,cardAt,keyPort,
      run_right,signature_key A z j hj,lookup_phantom _ hg]
  rw [realLabel,e.less_iff hf]
  exact iff_of_false (lt_irrefl _) hg

theorem pigment_read (hj : (A.span j).internal N Q) (hg : genuine (A.atGroup z j))
    (hu : q.val < (A.span j).count) :
    Reads y (pigment N Q P w) (A.colors z D j ⟨q.val,hu⟩).val := by
  rw [Reads,pigment,run_thenNet,u.entry]
  exact dye_eq A D z h j hj hg q hu

theorem den_read (hj : (A.span j).internal N Q) (hg : genuine (A.atGroup z j)) :
    Reads y (newDen N Q P w) ((A.span j).den * fan (A.atGroup z j)) := by
  have hb : fan (A.atGroup z j) ≤ 64*Q*maxColors Q :=
    (fan_high h.four _ hg).trans (Nat.le_mul_of_pos_left _ (by have := h.four; omega))
  have hm : (A.span j).den * fan (A.atGroup z j) < 2^w := by
    rw [Nat.mul_comm]
    exact ((Nat.mul_le_mul_right _ hb).trans hj).trans_lt
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt h.capacity)
  have hd : Reads y (wordAt N Q P w 3) (A.span j).den := by
    refine Reads.of_eq ?_ ((Nat.le_mul_of_pos_right _ (NeZero.pos _)).trans_lt hm)
    rw [wordAt,run_thenNet,u.header]
    rfl
  exact hd.mul (u.fan_read hj hg) hm

theorem count_read (hj : (A.span j).internal N Q) (hg : genuine (A.atGroup z j))
    (c : ZMod (fan (A.atGroup z j))) :
    Reads y (population N Q P w (hueAt h.four _ hg c)) (Load.count (A.colors z D j) c) := by
  refine Reads.of_eq (u.count hj hg c) ?_
  have he := Fintype.card_le_of_embedding (Bucket.order (A.colors z D j) c).toEmbedding
  simp only [Fintype.card_fin] at he
  exact he.trans_lt ((A.fits j).trans_lt u.slots.lt)

end Ready

end CoulombDynamics.Partition.Window.Dispatch
