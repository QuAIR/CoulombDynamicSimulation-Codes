module

public import CoulombDynamics.Uniform.Stream.PacedClusterPort

/-!
# Cost and accuracy of the active packets and the intervening ticks

The exact gate count consists of one gate per active visit and one
per cut. In particular, every requested time ends a nonempty segment.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Cluster

open Execution Model Returns Returns.Streaming FinalTime.Builder
open Rotation
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)

variable {n m g C L k R d w : ℕ} {r : Overhead}
    {P : Parameters} {ε h a : ℝ} {b : Picture}
    {B : Board n m g C L d r} {q : Packet C L d} {hn : 1 ≤ n}

def pacedBudget (r : Overhead) : Overhead := portFee r + 1

theorem exact_size {l : Run n m g w} (hg : l.gaps = List.replicate k h) (a : ℝ) (R : ℕ) :
    (expand a R l).gaps = repeatBlock (cluster h a R) k ∧
    (∀ z ∈ expand a R l, 1 ≤ z.gates.length) ∧
    (expand a R l).word.length = l.word.length + k*(R+1) := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => exact ⟨rfl,by simp [expand],by simp [expand]⟩
    | succ k => simp [List.replicate_succ] at hg
  | cons z l ih =>
    cases k with
    | zero => simp at hg
    | succ k =>
      rw [Timeline.gaps_cons,List.replicate_succ,List.cons.injEq] at hg
      obtain ⟨hg',hpos,hcost⟩ := ih hg.2
      rw [expand_cons,hg.1]
      refine ⟨?_,?_,?_⟩
      · rw [Timeline.gaps_cons,Timeline.gaps_append,delays_gaps,hg',repeatBlock]
        rfl
      · intro y hy
        rw [List.mem_cons,List.mem_append] at hy
        rcases hy with rfl|hy|hy
        · simp
        · exact delays_nonempty _ _ _ _ _ _ _ hy
        exact hpos _ hy
      · simp only [Timeline.word_cons,Timeline.word_append,List.length_append,delays_length,
          reserve_length,List.length_singleton,hcost,Nat.succ_mul]
        omega

def repeated (B : Board n m g C L d r) (hn : 1 ≤ n) (q : Packet C L d)
    (k R : ℕ) (h a : ℝ) : Run n m g (r L+1) :=
  expand a R (B.periodRun hn h 0 (List.replicate k q))

structure PacedBatch (P : Parameters) (h a : ℝ) (k R : ℕ) (ε : ℝ)
    (B : Board n m g C L d r) (hn : 1 ≤ n) (q : Packet C L d) : Prop where
  priced : B.Priced P (List.replicate k h) (List.replicate k q)
  exact : RunSpec P B.mode (3*ε/4) (repeatBlock (cluster h a R) k)
    (returnBound (pacedBudget r L) n m k P 1) (repeated B hn q k R h a)
  count : (repeated B hn q k R h a).word.length = (B.log 0 (List.replicate k q)).length + k*(R+1)
  positive : ∀ z ∈ repeated B hn q k R h a, 1 ≤ z.gates.length

theorem priced_visits (hB : B.Priced P (List.replicate k h) (List.replicate k q))
    (ht : (k:ℝ)*h = 1) :
    ((B.log 0 (List.replicate k q)).length:ℝ) ≤ returnBound (portFee r L) n m k P 1 := by
  have hv := hB.2.2
  rw [List.length_replicate (a:=h),List.sum_replicate,nsmul_eq_mul,ht] at hv
  refine le_trans ?_ hv
  apply Nat.cast_le.mpr
  unfold cost
  omega

theorem paced_batch_le (hn : 1 ≤ n) (ha : P.Admissible n C) (he : 0 < ε) (he' : ε < 1/2)
    (hk : 1 ≤ k) (hh : 0 < h) (ht : (k:ℝ)*h = 1) (ha' : 0 ≤ a) (hR : R+1 ≤ n)
    (hclose : (R:ℝ)*a*Returns.speed P n m g ≤ ε/4)
    (hL : outputLog n m 1 (ε/2) k ≤ L)
    (B : Board n m g C L (Nat.clog 2 k) r)
    (hF : Valid P 1 (ε/2/k/3) B.provider.base)
    (s : ∀ t : ℝ, Supply P t)
    (hf : B.code = ((s 1).sample (L+7)).prefactor.code)
    (hu : h ≤ (2:ℝ)^L) : PacedBatch P h a k R ε B hn (answer C _ s hh.le hu) := by
  let gaps := List.replicate k h
  have pos : ∀ t ∈ gaps, 0 < t := fun t ht => (List.mem_replicate.mp ht).2.symm ▸ hh
  have hsize : gaps.length = k := List.length_replicate
  have hsum : gaps.sum = 1 := by
    rw [show gaps = List.replicate k h from rfl,List.sum_replicate,nsmul_eq_mul,ht]
  have hj : outputLog n m gaps.sum (ε/2) gaps.length ≤ L := by rw [hsize,hsum]; exact hL
  have hv : Valid P gaps.sum (ε/2/gaps.length/3) B.provider.base := by
    rw [hsum,hsize]
    exact hF
  let d := Nat.clog 2 k
  let input := List.replicate k (answer C d s hh.le hu)
  let items := schedule L d gaps pos s
  have h₁ : input.map B.requestOf = requests (consult B.provider.base s) items :=
    repeated_request B s k pos hh.le hu
  obtain ⟨l,hl,hr,_⟩ := streamed_by_le hn B.hm ha he he' gaps pos (by omega) hj hv s B.mode
  have hc : Executed (r:=r) B.reference (consult B.provider.base s) P B.mode ε items l := by
    unfold Board.reference
    rw [hf]
    change Executed (r:=r)
      (driver n g B.hm L (Nat.clog 2 gaps.length) r ((s gaps.sum).sample (L+7)).prefactor.code B.mode)
      (consult B.provider.base s) P B.mode ε (schedule L (Nat.clog 2 gaps.length) gaps pos s) l at hl
    rw [hsize,hsum] at hl
    exact hl
  have hg : items.map Item.delay = gaps := schedule_delays _ _ _ _ _
  have hg' : items.length = k := by
    have := congrArg List.length hg
    rw [List.length_map,hsize] at this
    exact this
  have herr : (k:ℝ)*(ε/2/items.length) + R*a*Returns.speed P n m g ≤ 3*ε/4 := by
    rw [hg',mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
    linarith
  have hprice := B.priced hn gaps ((s 1).sample (L+7)).prefactor hf h₁ hg hc.pass
  have hbody (i : ℕ) : Board.bodyGates (B.log 0 (input.take i)) = Timeline.word (l.take i) :=
    B.body_decoded (B.prefixes ((s 1).sample (L+7)).prefactor hf h₁ hc.pass i)
  have hsub : l.gaps = List.replicate input.length h := by
    rw [hr.1]
    unfold input gaps
    rw [List.length_replicate]
  have hs := B.period_steps hn h 0 hsub hbody hc.pass.steps
  have hperiod : (B.periodRun hn h 0 input).gaps = List.replicate k h := by
    rw [B.period_gaps hn h]
    unfold input
    rw [List.length_replicate]
  have hclean : CleanReturns (recordCode m g) B.mode P (3*ε/4)
      (expand a R (B.periodRun hn h 0 input)) := by
    apply along (e:=0) hperiod hs ha' (by positivity) (by simpa using herr) []
    rw [Accurate,target_zero]
    exact Clean.nil _ _
  obtain ⟨hgap,hpos,hcount⟩ := exact_size hperiod a R
  rw [B.period_length hn h] at hcount
  refine ⟨hprice,⟨hgap,?_,hclean,hclean.reduced,hclean.certified⟩,hcount,hpos⟩
  unfold repeated
  rw [hcount,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hh' := with_delays (k:=k) (B:=portFee r L) (m:=m) (P:=P) hh.le hR
  rw [ht] at hh'
  exact (add_le_add_left (priced_visits hprice ht) _).trans hh'

end CoulombDynamics.Uniform.Clock.Cluster
