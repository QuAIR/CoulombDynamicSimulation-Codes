module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Screen

/-!
# One-based addresses for fresh headers and stable payloads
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

variable {I : Type} [Fintype I] [DecidableEq I] {a b : ℕ}
  {x : Bits I} {u v : WordNet I w}

theorem add_digits (hu : u.run x = digits w a) (hv : v.run x = digits w b) :
    (Natural.sum u v).run x = digits w (a+b) := by
  rw [Natural.sum,run_thenNet,run_fork,hu,hv]
  exact Segment.add_digits a b

def selectHue (key : WordNet I w) (values : Hue Q → WordNet I w) :=
  Partition.Row.choose (fun i => eqv (Natural.literal _ w i.val) key) values (Address.entries _)

theorem selectHue_eq (hc : maxColors Q < 2^w) (values : Hue Q → WordNet I w) (t : Hue Q)
    (ht : Reads x u t.val) : (selectHue u values).run x = (values t).run x := by
  apply Partition.Row.choose_some _ _ _ _ t (by simp)
  intro i
  exact ((Reads.fixed _ (i.isLt.trans hc)).eqv_iff ht).trans Fin.val_injective.eq_iff

end

def lowerWord (N Q P w : ℕ) := minus (upperWord N Q P w) (wordAt N Q P w 1)

def childWidth (N Q P w : ℕ) := quotient (wordAt N Q P w 1) (fanout N Q P w)

def needed (N Q P w R : ℕ) :=
  (invoke N Q P w R).times
    (less (wordAt N Q P w 0) (product (fanout N Q P w) (childWidth N Q P w)))

def formAddress (N Q P w R : ℕ) :=
  mux (needed N Q P w R)
    (Natural.sum (Natural.sum (lowerWord N Q P w) (wordAt N Q P w 0)) (Natural.literal _ w 1))
    (Natural.literal _ w 0)

def destination (N Q P w : ℕ) :=
  let c := pigment N Q P w
  Natural.sum (Natural.sum (lowerWord N Q P w) (product c (childWidth N Q P w)))
    (selectHue c (rankWord N Q P w))

def parcelAddress (N Q P w R : ℕ) :=
  mux ((invoke N Q P w R).times ((book N Q P w).thenNet (Read.used w)))
    (destination N Q P w) (Natural.literal _ w 0)

theorem needed_off {y : Bits (Ticket N Q P w)} (hb : (book N Q P w).run y = 0) :
    (needed N Q P w R).run y () ≠ 1 := by
  rw [needed,run_times,ne_eq,bit_and]
  exact fun e => invoke_off hb e.1

namespace Ready

variable [NeZero Q] [Fintype J]
  {A : Layout N S J V} {D : System n m g N w σ V} {z : A.Names Q P}
  {h : Widths N Q w} {j : J} {q : Fin (A.len j)} {y : Bits (Ticket N Q P w)}
  (u : Ready A D z h j q y)

include u

theorem lower (hr : R < 2^w) (ha : A.run z D R j) :
    Reads y (lowerWord N Q P w) ((A.splitAt z D h.four R).base j) := by
  let F := A.splitAt z D h.four R
  have hu : (upperWord N Q P w).run y = digits w (F.base j + A.len j) := by
    rw [u.upper,show A.bill z j = A.len j from ite_eq_left ha.2.1,
      show F.base j = _ from A.splitAt_base z D h.four R j ha]
  have hx := Reads.of_eq hu ((F.end_le j ha).trans_lt hr)
  have he := hx.sub u.slots (Nat.le_add_left ..)
  rw [Nat.add_sub_cancel] at he
  exact he

theorem width_read (ha : A.run z D R j) :
    Reads y (childWidth N Q P w) ((A.splitAt z D h.four R).blockSize j) :=
  u.slots.div (u.fan_read ha.2.1.1 ha.2.2.1) (NeZero.pos _)

theorem needed_iff (hs : S < 2^w) (hr : R < 2^w) :
    (needed N Q P w R).run y () = 1 ↔ (A.splitAt z D h.four R).needed j q := by
  let F := A.splitAt z D h.four R
  rw [needed,run_times,bit_and,u.invoke_iff hs hr]
  change A.run z D R j ∧ _ ↔ A.run z D R j ∧ _
  refine and_congr_right fun ha => ?_
  exact u.offset.less_iff ((u.fan_read ha.2.1.1 ha.2.2.1).mul (u.width_read ha)
    ((F.fullBlocks j).trans_lt u.slots.lt))

theorem formAddress_eq (hs : S < 2^w) (hr : R < 2^w) :
    (formAddress N Q P w R).run y = digits w ((A.splitAt z D h.four R).formCode j q) := by
  let F := A.splitAt z D h.four R
  rw [formAddress,run_mux,Split.formCode]
  by_cases he : F.needed j q
  · rw [ite_eq_left ((u.needed_iff hs hr).mpr he),ite_eq_left he]
    exact add_digits (add_digits (u.lower hr he.1).eq u.offset.eq) rfl
  rw [ite_eq_right (mt (u.needed_iff hs hr).mp he),ite_eq_right he]
  rfl

theorem destination_eq (hr : R < 2^w) (ha : A.run z D R j) (hu : q.val < (A.span j).count) :
    let F := A.splitAt z D h.four R
    let i : Fin (A.span j).count := ⟨q.val,hu⟩
    let c := A.colors z D j i
    (destination N Q P w).run y =
      digits w (F.base j + c.val * F.blockSize j + Bucket.preceding (A.colors z D j) c i + 1) := by
  let F := A.splitAt z D h.four R
  let c := A.colors z D j ⟨q.val,hu⟩
  let t := hueAt h.four _ ha.2.2.1 c
  have hd := u.pigment_read ha.2.1.1 ha.2.2.1 hu
  have hb : c.val * F.blockSize j < 2^w := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (ZMod.val_lt c).le) ?_
    exact (F.fullBlocks j).trans_lt u.slots.lt
  have he := hd.mul (u.width_read ha) hb
  dsimp only [destination]
  rw [Nat.add_assoc (_ + _)]
  exact add_digits (add_digits (u.lower hr ha).eq he.eq)
    ((selectHue_eq h.colors (rankWord N Q P w) t hd).trans (u.rank ha.2.1.1 ha.2.2.1 hu))

theorem parcelAddress_eq (hs : S < 2^w) (hr : R < 2^w) :
    (parcelAddress N Q P w R).run y = digits w ((A.splitAt z D h.four R).parcelCode j q) := by
  let F := A.splitAt z D h.four R
  rw [parcelAddress,run_mux,run_times,Split.parcelCode]
  have he : (invoke N Q P w R).run y () *
      ((book N Q P w).thenNet (Read.used w)).run y () = 1 ↔
      F.run j ∧ q.val < (A.span j).count := by
    rw [bit_and,u.invoke_iff hs hr,u.used]
    rfl
  by_cases ha : F.run j
  · rw [ite_eq_left ha]
    by_cases hu : q.val < (A.span j).count
    · rw [ite_eq_left (he.mpr ⟨ha,hu⟩),dite_eq_left hu]
      exact u.destination_eq hr ha hu
    rw [ite_eq_right (fun hh => hu (he.mp hh).2),dite_eq_right hu]
    rfl
  rw [ite_eq_right (fun hh => ha (he.mp hh).1),ite_eq_right ha]
  rfl

end Ready

end CoulombDynamics.Partition.Window.Dispatch
