module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Checks

/-!
# Testing every actual bucket and excluding padding labels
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

variable {I T : Type} [Fintype I] [DecidableEq I] (f : T → Network I Unit)

def allOf : List T → Network I Unit
  | [] => fixed I 1
  | i :: l => (f i).times (allOf l)

theorem allOf_iff (x : Bits I) (l : List T) :
    (allOf f l).run x () = 1 ↔ ∀ i ∈ l, (f i).run x () = 1 := by
  induction l with
  | nil => simp [allOf]
  | cons i l ih => simp [allOf,bit_and,ih]

theorem size_allOf (l : List T) {r : ℕ} (hr : ∀ t, (f t).size ≤ r) :
    (allOf f l).size ≤ 1 + l.length * (r+7) := by
  induction l with
  | nil => simp [allOf]
  | cons i l ih =>
    rw [allOf,size_times,List.length_cons,Nat.succ_mul]
    have := hr i
    omega

end

def allow (N Q P w : ℕ) (t : Hue Q) :=
  ((less (Natural.literal _ w t.val) (fanout N Q P w)).times
    (loadTest Q N (population N Q P w t) (newDen N Q P w))).negate

def screen (N Q P w : ℕ) := allOf (allow N Q P w) (Address.entries _)

def invoke (N Q P w R : ℕ) :=
  (admitted N Q P w R).times ((realLabel N Q P w).times (screen N Q P w))

theorem invoke_off {y : Bits (Ticket N Q P w)} (hb : (book N Q P w).run y = 0) :
    (invoke N Q P w R).run y () ≠ 1 := by
  rw [invoke,run_times,ne_eq,bit_and]
  exact fun e => admitted_off hb e.1

namespace Ready

variable [NeZero Q] [Fintype J]
  {A : Layout N S J V} {D : System n m g N w σ V} {z : A.Names Q P}
  {h : Widths N Q w} {j : J} {q : Fin (A.len j)} {y : Bits (Ticket N Q P w)}
  (u : Ready A D z h j q y)

include u

theorem allow_iff (hj : (A.span j).internal N Q) (hg : genuine (A.atGroup z j)) (t : Hue Q) :
    (allow N Q P w t).run y () = 1 ↔
      ¬ (t.val < fan (A.atGroup z j) ∧
        Load.tooMany Q N ((A.span j).den * fan (A.atGroup z j))
          (Load.count (A.colors z D j) (t.val : ZMod (fan (A.atGroup z j))))) := by
  rw [allow,run_negate,bit_not,ne_eq,run_times,bit_and,
    (Reads.fixed _ (t.isLt.trans h.colors)).less_iff (u.fan_read hj hg)]
  by_cases ht : t.val < fan (A.atGroup z j)
  · let c : ZMod (fan (A.atGroup z j)) := t.val
    have he : hueAt h.four _ hg c = t := Fin.ext (ZMod.val_natCast_of_lt ht)
    have hm := u.count_read hj hg c
    rw [he] at hm
    have hN : N < 2^w := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt h.capacity
    rw [load_correct hN h.order hm (u.den_read hj hg)]
  simp [ht]

theorem screen_iff (hj : (A.span j).internal N Q) (hg : genuine (A.atGroup z j)) :
    (screen N Q P w).run y () = 1 ↔ A.permitted z D j := by
  have hp := Nat.mul_pos (A.span j).positive (NeZero.pos (fan (A.atGroup z j)))
  rw [screen,allOf_iff,Layout.permitted,Span.nominal,div_div,
    ← Nat.cast_mul,Load.rejected_iff _ _ _ hp]
  simp only [Address.mem,forall_const,u.allow_iff hj hg]
  constructor
  · rintro hall ⟨c,hc⟩
    apply hall (hueAt h.four _ hg c)
    refine ⟨ZMod.val_lt _,?_⟩
    simpa only [hueAt,ZMod.natCast_zmod_val] using hc
  intro hn t he
  exact hn ⟨_,he.2⟩

theorem invoke_iff (hs : S < 2^w) (hr : R < 2^w) :
    (invoke N Q P w R).run y () = 1 ↔ A.run z D R j := by
  simp only [invoke,run_times,bit_and,u.admitted_iff hs hr,Layout.run]
  constructor
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩
    have hg := (u.realLabel_iff hb.1).mp hc
    exact ⟨ha,hb,hg,(u.screen_iff hb.1 hg).mp hd⟩
  rintro ⟨ha,hb,hc,hd⟩
  exact ⟨⟨ha,hb⟩,(u.realLabel_iff hb.1).mpr hc,(u.screen_iff hb.1 hc).mpr hd⟩

end Ready

end CoulombDynamics.Partition.Window.Dispatch
