module

public import CoulombDynamics.Uniform.Stream.ClockCharge

/-!
# Accounting along a single chronological pass

Casting the public horizon to the numeric controller limit is done
once. The local cost theorem is applied separately to each consumed
delay. The physical timeline and the controller trace are matched in
the same induction, so each delimiter marks the corresponding prefix.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model FinalTime.Builder Returns Returns.Streaming
open Stream.Cursor
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)

variable {n m g C L a k z : ℕ} {P : Parameters} {t T δ : ℝ} {r : Overhead}
    {W : Type} {mode : Picture}

abbrev Body (W : Type) := ℝ → ℤ → Stream (Gate W)

def request (F : Body W) (v : Item (L+7) a) : Request W := (word v,F v.delay v.selector)

def requests (F : Body W) (items : List (Item (L+7) a)) := items.map (request F)

def Approved (width : ℕ) (F : Body W) (items : List (Item (L+7) a)) :=
  ∀ v ∈ items, Program.Printable width (F v.delay v.selector).emit

structure Ledger (D : Reader (Register n m g (r L))) (F : Body (Register n m g (r L)))
    (P : Parameters) (mode : Picture) (δ t : ℝ) (z : ℕ) (items : List (Item (L+7) a))
    (l : Run n m g (r L)) : Prop where
  gaps : l.gaps = items.map Item.delay
  steps : Steps (recordCode m g) mode P δ t l
  gates : ∀ v ∈ l, (v.gates.length:ℝ) ≤ gateBound (overhead r L) n m P v.gap
  streams : ∀ v ∈ l, Nonempty (Walk (chargeOf (overhead r L) n m P v)
    (charge r L) (charge r L) v.gates)
  sources : Approved (r L) F items → ∀ v ∈ l, Program.Printable (charge r L) v.gates
  ready : D.Ready z (requests F items) (memory r L)
  markers : (D.journal z (requests F items)).filterMap Dispatch.out = marked l
  prefixes : ∀ i, (D.journal z (requests F (items.take i))).filterMap Dispatch.out =
    marked (l.take i)
  local_cost : ∀ e ∈ D.journal z (requests F items), e.access ≤ 3*D.rate+1
  total : ((cost (D.journal z (requests F items)) + items.length*time:ℕ):ℝ) ≤
    returnBound (fee r L) n m items.length P (elapsed items)

theorem ledger (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (hd : 0 < δ) (hd' : δ < 1/2) (hL : budgetLog n m T (δ/3) ≤ L)
    (hT : T ≤ 2^L) (f : DyadicSample (L+7) (physicalPrefactor P)) (mode : Picture)
    (F : Body (Register n m g (r L)))
    (hF : ∀ h, 0 < h → h ≤ T → ∀ i, Suitable P h δ r L (F h i))
    (items : List (Item (L+7) a)) (ht : t+elapsed items ≤ T)
    (hk : k+items.length ≤ 2^a) (hz : Acc (L+7+a+1) t k z) :
    ∃ l : Run n m g (r L),
      Ledger (r:=r) (driver n g hm L a r f.code mode) F P mode δ t z items l := by
  let D := driver n g hm L a r f.code mode
  induction items generalizing t k z with
  | nil =>
    refine ⟨[],rfl,trivial,by simp,by simp,by simp,D.ready_nil _ _,rfl,by intro i; simp [requests,Reader.journal,marked],?_,?_⟩
    · intro e he
      exact False.elim (List.not_mem_nil he)
    simp [requests,Reader.journal,elapsed,cost,returnBound]
  | cons v items ih =>
    have he : elapsed (v::items) = v.delay + elapsed items := by simp [elapsed]
    rw [he,← add_assoc] at ht
    rw [List.length_cons] at hk
    have hh : t + v.delay ≤ T := by linarith [elapsed_nonneg items]
    have ht' := hz.positive
    have hv : v.delay ≤ T := by linarith
    have hv' := v.positive
    have hs := advance hz (hh.trans hT) v.sample hv'.le (by omega)
    let q := request F v
    let u := D.reading z q
    let s := D.render u q.2
    obtain ⟨l,hl⟩ := ih (t:=t+v.delay) ht (by omega : k+1+items.length ≤ 2^a) hs.acc
    obtain ⟨hc,hg,hb⟩ := rendered hn hm ht' hv' hh hd hd' hL hs f mode (hF _ hv' hv v.selector)
    have hi : FinalTime.Instance P n m C v.delay (δ/3) :=
      ⟨ha,hn,hm,hv'.le,by linarith,by linarith⟩
    have hx : Checked D.cap D.rate (volume n (gateBound (overhead r L) n m P v.delay))
        (D.row z q) (s.emit.map some ++ [none]) :=
      verify (r:=r) (s:=s) hi ((log_mono _ _ hv'.le hv hi.accuracy le_rfl).trans hL) hb
    have hb' : Walk.cursorBits D.cap D.rate D.rate ≤ memory r L :=
      limit_fits (overhead r) (burst r) (by have := budgetLog_min n m T (δ/3); omega)
    have hready := D.ready_cons (q:=q) hl.ready
      (hz.bound (by linarith : t ≤ 2^L) (by omega))
      ((input v.sample hv'.le).bound (hv.trans hT) (Nat.two_pow_pos a))
      (hs.acc.bound (hh.trans hT) (by omega)) hx hb'
    have hj : D.journal z (requests F (v::items)) =
        events D.cap D.rate (D.row z q) ++ D.journal (u .prev) (requests F items) :=
      Reader.journal.eq_2 _ _ _ _
    refine ⟨⟨v.delay,s.emit⟩::l,?_,?_,?_,?_,?_,hready,?_,?_,?_,?_⟩
    · rw [Timeline.gaps_cons,hl.gaps,List.map_cons]
    · rw [Returns.Steps]
      exact ⟨hc,hl.steps⟩
    · intro x h
      rcases List.mem_cons.mp h with rfl|h
      · exact hg
      exact hl.gates x h
    · intro x h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨s,rfl,hb⟩
      exact hl.streams x h
    · intro hsrc x h
      rcases List.mem_cons.mp h with rfl|h
      · exact render_printable (r:=r) hn hm ht' hv' hh hd hd' hL hs f mode
          (hsrc v List.mem_cons_self)
      exact hl.sources (fun i hi => hsrc i (List.mem_cons_of_mem v hi)) x h
    · have hh' : (D.journal (u .prev) (requests F items)).filterMap Dispatch.out = marked l := hl.markers
      rw [hj,List.filterMap_append,hx.output,hh']
      rfl
    · intro i
      cases i with
      | zero => rfl
      | succ i =>
        have hh' : (D.journal (u .prev) (requests F (items.take i))).filterMap Dispatch.out =
            marked (l.take i) := hl.prefixes i
        rw [List.take_succ_cons,List.take_succ_cons]
        change (events D.cap D.rate (D.row z q) ++
          D.journal (u .prev) (requests F (items.take i))).filterMap Dispatch.out = _
        rw [List.filterMap_append,hx.output,hh']
        rfl
    · intro e he
      rw [hj] at he
      exact (List.mem_append.mp he).elim (hx.small e) (hl.local_cost e)
    · have ha' := fee_bound (r:=r) (L:=L) hn hv'.le hx
      rw [hj,cost_append,List.length_cons,Nat.succ_mul,he,returnBound_add]
      refine le_trans (le_of_eq ?_) (add_le_add ha' hl.total)
      rw [← Nat.cast_add]
      exact congrArg Nat.cast (by rw [Nat.add_comm (items.length*time) time,Nat.add_add_add_comm]; rfl)

end CoulombDynamics.Uniform.Clock
