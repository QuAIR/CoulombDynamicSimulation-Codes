module

public import CoulombDynamics.Partition.Addresses

/-!
# Production of fresh interval headers from parent row offsets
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

variable {I : Type} [Fintype I] [DecidableEq I] {a b c d : ℕ}
  {x : Bits I} {t l m s : WordNet I w}

def draw (t l m s : WordNet I w) : Network I (Header w) :=
  (fixed _ 1).fork ((fixed _ 1).fork ((less t m).fork
    (Partition.Row.collect ![t,l,m,s,Natural.literal _ w 0])))

theorem draw_eq (ht : Reads x t a) (hl : Reads x l b) (hm : Reads x m c) (hs : Reads x s d) :
    (draw t l m s).run x = plain w a b c d := by
  funext r
  rcases r with ⟨⟩|⟨⟩|⟨⟩|⟨i,j⟩
  · rfl
  · rfl
  · change (less t m).run x () = if a < c then 1 else 0
    rw [bit_eq,ht.less_iff hm]
    split <;> simp_all
  change (Partition.Row.collect ![t,l,m,s,Natural.literal _ w 0]).run x (i,j) = _
  rw [Partition.Row.run_collect]
  fin_cases i
  · exact congrFun ht.eq j
  · exact congrFun hl.eq j
  · exact congrFun hm.eq j
  · exact congrFun hs.eq j
  rfl

end

def subslot (N Q P w : ℕ) := remainder (wordAt N Q P w 0) (childWidth N Q P w)
def number (N Q P w : ℕ) := quotient (wordAt N Q P w 0) (childWidth N Q P w)
def children (N Q P w : ℕ) := selectHue (number N Q P w) (population N Q P w)

def template (N Q P w R : ℕ) :=
  mux (needed N Q P w R)
    (draw (subslot N Q P w) (childWidth N Q P w) (children N Q P w) (newDen N Q P w))
    (constant _ 0)

namespace Ready

variable [NeZero Q] [Fintype J]
  {A : Layout N S J V} {D : System n m g N w σ V} {z : A.Names Q P}
  {h : Widths N Q w} {j : J} {q : Fin (A.len j)} {y : Bits (Ticket N Q P w)}
  (u : Ready A D z h j q y)

include u

theorem children_read (he : (A.splitAt z D h.four R).needed j q) :
    let F := A.splitAt z D h.four R
    Reads y (children N Q P w) (Load.count (F.color j) ↑(q.val/F.blockSize j)) := by
  let F := A.splitAt z D h.four R
  have ha : A.run z D R j := he.1
  let c : ZMod (fan (A.atGroup z j)) := ↑(q.val / F.blockSize j)
  let t := hueAt h.four _ ha.2.2.1 c
  have hp := F.blockSize_pos h.four j he.1
  have ht : q.val / F.blockSize j < fan (A.atGroup z j) :=
    (Nat.div_lt_iff_lt_mul hp).mpr he.2
  have hv : t.val = q.val / F.blockSize j := ZMod.val_natCast_of_lt ht
  have hx : Reads y (number N Q P w) t.val := by
    rw [hv]
    exact u.offset.div (u.width_read ha) hp
  have hm := u.count_read ha.2.1.1 ha.2.2.1 c
  rw [Reads,children,selectHue_eq h.colors (population N Q P w) t hx]
  exact hm

theorem template_eq (hs : S < 2^w) (hr : R < 2^w) :
    (template N Q P w R).run y = (A.splitAt z D h.four R).sketch w j q := by
  let F := A.splitAt z D h.four R
  rw [template,run_mux,Split.sketch]
  by_cases he : F.needed j q
  · rw [ite_eq_left ((u.needed_iff hs hr).mpr he),ite_eq_left he]
    have ha : A.run z D R j := he.1
    have hw := u.width_read ha
    exact draw_eq (u.offset.mod hw (F.blockSize_pos h.four j he.1)) hw
      (u.children_read he) (u.den_read ha.2.1.1 ha.2.2.1)
  rw [ite_eq_right (mt (u.needed_iff hs hr).mp he),ite_eq_right he]
  rfl

end Ready

end CoulombDynamics.Partition.Window.Dispatch
