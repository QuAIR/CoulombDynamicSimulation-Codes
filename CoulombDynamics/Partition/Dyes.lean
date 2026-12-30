module

public import CoulombDynamics.Partition.Charges
public import CoulombDynamics.Partition.KeyCost

/-!
# Coherent evaluation on each physical record and per-color count bits
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Workspace Workspace.Network Workspace.Routing Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

structure Widths (N Q w : ℕ) : Prop where
  Qlo : 128 ≤ Q
  wide : Q ≤ w
  records : 0 < N
  capacity : 2*N < 2^w

theorem Widths.four (h : Widths N Q w) : 4 ≤ Q := by have := h.Qlo; omega
theorem Widths.leaves (h : Widths N Q w) : leafWidth Q < 2^w := leaf_word h.Qlo h.wide
theorem Widths.colors (h : Widths N Q w) : maxColors Q < 2^w := max_word h.Qlo h.wide
theorem Widths.order (h : Widths N Q w) : Q < 2^w :=
  h.wide.trans_lt (Nat.lt_two_pow_self)
theorem Widths.one (h : Widths N Q w) : 1 < 2^w := by
  have := h.records
  have := h.capacity
  omega

abbrev Hue (Q : ℕ) := Fin (maxColors Q)

def rangeWord (N Q P w : ℕ) :=
  (keyPort N Q P w).thenNet (ControlWord.lookup (SeedWires N Q P) Q w)

def dye (N Q P w : ℕ) :=
  ((keyPort N Q P w).fork ((headerPort N Q P w).thenNet (Read.address w))).thenNet (tint N Q P w)

def vote (N Q P w : ℕ) (t : Hue Q) :=
  let e := headerPort N Q P w
  let v := (e.thenNet (Read.used w)).times (eqv (dye N Q P w) (Natural.literal _ w t.val))
  (e.thenNet (Read.first w)).fork (mux v (Natural.literal _ w 1) (Natural.literal _ w 0))

def ballots (N Q P w : ℕ) := Partition.Row.collect (vote N Q P w)

variable [NeZero Q]

theorem tint_genuine (h : Widths N Q w) (idx : V ↪ Fin (2*N)) (v : V)
    (a : InternalName N Q P) (hg : genuine a) :
    (tint N Q P w).run (Sum.elim (key _ _ a) (digits w (idx v).val)) =
      digits w (ControlWord.colors idx a v).val := by
  rcases a with ⟨⟨s,i|b⟩,t⟩
  · exact tint_eval h.records h.Qlo idx v ((idx v).isLt.trans h.capacity) i s t
  simp [genuine] at hg

omit [NeZero Q] in
theorem lookup_genuine (a : InternalName N Q P) (hg : genuine a) :
    (ControlWord.lookup (SeedWires N Q P) Q w).run (key _ _ a) = digits w (fan a) := by
  rcases a with ⟨⟨s,i|b⟩,t⟩
  · exact lookup_node s i t
  simp [genuine] at hg

omit [NeZero Q] in
theorem lookup_phantom (a : InternalName N Q P) (hg : ¬ genuine a) :
    (ControlWord.lookup (SeedWires N Q P) Q w).run (key _ _ a) = digits w 0 := by
  rcases a with ⟨⟨s,i|b⟩,t⟩
  · simp [genuine] at hg
  rw [digits_zero]
  exact lookup_padding s b t

def hueAt (hQ : 4 ≤ Q) (a : InternalName N Q P) (hg : genuine a) (c : ZMod (fan a)) :
    Hue Q := ⟨c.val,(ZMod.val_lt c).trans_le (fan_high hQ _ hg)⟩

variable (A : Layout N S J V) (D : System n m g N w σ V) (z : A.Names Q P)
  (h : Widths N Q w) (j : J) (hj : (A.span j).internal N Q) (hg : genuine (A.atGroup z j))

include h hj hg in
theorem dye_eq (q : Fin (A.len j)) (hq : q.val < (A.span j).count) :
    Reads (cardAt A D z j q) (dye N Q P w) (A.colors z D j ⟨q.val,hq⟩).val := by
  refine Reads.of_eq ?_ ((ZMod.val_lt _).trans ((fan_high h.four _ hg).trans_lt h.colors))
  rw [dye,run_thenNet,run_fork,run_thenNet,cardAt,keyPort,headerPort,run_left,run_right,
    signature_key A z j hj]
  let i : Fin (A.span j).count := ⟨q.val,hq⟩
  have he : (Read.address w).run (A.metadata D j q) =
      digits w (((A.span j).e.trans D.index) i).val := by
    rw [Layout.metadata,Layout.location,dite_eq_left hq]
    rfl
  rw [he]
  exact tint_genuine h ((A.span j).e.trans D.index) i _ hg

omit [NeZero Q] in
include h in
theorem vote_head (q : Fin (A.len j)) (t : Hue Q) :
    Segment.mark ((vote N Q P w t).run (cardAt A D z j q)) = 1 ↔ q.val = 0 :=
  (A.readout D h.capacity j q).first

theorem used_iff (q : Fin (A.len j)) :
    (Read.used w).run (A.metadata D j q) () = 1 ↔ q.val < (A.span j).count := by
  change A.chosen j q = 1 ↔ _
  simp [Layout.chosen]

include h hj hg in
theorem vote_count (q : Fin (A.len j)) (c : ZMod (fan (A.atGroup z j))) :
    Segment.field ((vote N Q P w (hueAt h.four (A.atGroup z j) hg c)).run (cardAt A D z j q)) =
      digits w (Bucket.bit (A.colors z D j) c q.val) := by
  change (mux _ _ _).run _ = _
  rw [run_mux,run_times,run_thenNet]
  have hd : (headerPort N Q P w).run (cardAt A D z j q) = A.metadata D j q := rfl
  have hc := (ZMod.val_lt c).trans ((fan_high h.four _ hg).trans_lt h.colors)
  by_cases hq : q.val < (A.span j).count
  · have he := (dye_eq A D z h j hj hg q hq).eqv_iff (Reads.fixed _ hc)
    simp only [hd,bit_and,used_iff,hq,true_and,hueAt,he,(ZMod.val_injective _).eq_iff,
      Bucket.bit]
    split <;> rfl
  simp only [hd,bit_and,used_iff,hq,false_and,ite_false,Bucket.bit]
  rfl

end CoulombDynamics.Partition.Window.Dispatch
