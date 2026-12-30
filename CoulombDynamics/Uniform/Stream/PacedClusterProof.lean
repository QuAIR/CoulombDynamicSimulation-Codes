module

public import CoulombDynamics.Uniform.Stream.PacedClusterBatch
public import CoulombDynamics.Uniform.Stream.PacedClusterCut

/-!
# The physical clock train, including individual cut requests

Each repeated active period is rounded at the precision chosen for the
longer program. All gate positions, including the inserted identities
and the ticks, may incur independent local errors.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Cluster

open Execution Model Returns Returns.Streaming FinalTime.Builder
open Returns.Example Rotation
open CoulombDynamics.Frame (unitError unitError_pos)
open FinalTime (operationBits operationError)

variable {n m g C L k R d : ℕ} {r : Overhead}
    {P : Parameters} {ε h a : ℝ} {B : Board n m g C L d r}
    {q : Packet C L d} {hn : 1 ≤ n}

theorem increasing {W : Type} {l : Timeline W} (hx : ∀ z ∈ l, 1 ≤ z.gates.length)
    {i j : ℕ} (h₁ : i < j) (h₂ : j ≤ l.length) :
    (Timeline.word (l.take i)).length < (Timeline.word (l.take j)).length := by
  induction l generalizing i j with
  | nil => simp at h₂; omega
  | cons z l ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [List.length_cons] at h₂
      rw [List.take_succ_cons,Timeline.word_cons,List.length_append]
      cases i with
      | zero =>
        rw [List.take_zero,Timeline.word_nil,List.length_nil]
        have := hx z List.mem_cons_self
        omega
      | succ i =>
        rw [List.take_succ_cons,Timeline.word_cons,List.length_append]
        exact Nat.add_lt_add_left (ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
          (Nat.lt_of_succ_lt_succ h₁) (Nat.le_of_succ_le_succ h₂)) _

structure Distinct {W : Type} (k R : ℕ) (l : Timeline W) : Prop where
  length : l.length = k*(R+1)
  nonempty : ∀ z ∈ l, 1 ≤ z.gates.length
  order : ∀ i j : ℕ, i < j → j ≤ k*(R+1) →
    (Timeline.word (l.take i)).length < (Timeline.word (l.take j)).length

theorem distinct_of_gaps {W : Type} {l : Timeline W}
    (hg : l.gaps = repeatBlock (cluster h a R) k) (hx : ∀ z ∈ l, 1 ≤ z.gates.length) :
    Distinct k R l := by
  have he : l.length = k*(R+1) := by
    rw [← Timeline.length_gaps,hg,repeatBlock_length,cluster_length]
  exact ⟨he,hx,fun _ _ hi hj => increasing hx hi (hj.trans_eq he.symm)⟩

theorem repeated_printable (B : Board n m g C L d r) (hn : 1 ≤ n)
    (q : Packet C L d) (k R : ℕ) (h a : ℝ) :
    ∀ z ∈ repeated B hn q k R h a, Program.Printable (charge r L) z.gates := by
  let l := B.periodRun hn h 0 (List.replicate k q)
  have hs : ∀ z ∈ l, Program.Printable (charge r L) z.gates := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact (⟨x,rfl⟩ : Program.Labelled (charge r L) (x.map Tagged.gate)).printable
  have hg : l.gaps = List.replicate k h := by
    unfold l
    rw [B.period_gaps,List.length_replicate]
  exact all_sources (series (a:=a) (r:=R) (Y:=Program.Printable (charge r L)) hg hs)
    (fun _ x => x)

theorem PacedBatch.total (x : PacedBatch P h a k R ε B hn q)
    (hR : R+1 ≤ n) (ht : (k:ℝ)*h = 1) :
    let p := List.replicate k q
    (B.bill (pacedBudget r) p (B.pacedSymbols hn R p):ℝ) ≤
      returnBound (tariff r (pacedBudget r) L) n m k P 1 := by
  have hc : (repeated B hn q k R h a).length ≤ k*n := by
    rw [← Timeline.length_gaps,x.exact.1,repeatBlock_length,cluster_length]
    exact Nat.mul_le_mul_left _ hR
  have hs := x.priced.2.2
  rw [List.length_replicate (a:=h),List.sum_replicate,nsmul_eq_mul,ht] at hs
  exact combined (s:=pacedBudget r) zero_le_one (B.paced_symbols_eq hn h a R _)
    (B.paced_admitted hn R _) x.exact.2.1 hc hs

def Periodic (P : Parameters) (h a : ℝ) (k R : ℕ) (ε : ℝ)
    (B : Board n m g C L d r) (hn : 1 ≤ n) (q : Packet C L d) : Prop :=
  let G := returnBound (pacedBudget r L) n m k P 1
  let gaps := repeatBlock (cluster h a R) k
  let b := operationBits (pacedBudget r) L+1
  let input := List.replicate k q
  let t := B.pacedSymbols hn R input
  let l := repeated B hn q k R h a
  PacedBatch P h a k R ε B hn q ∧
  (B.bill (pacedBudget r) input t:ℝ) ≤ returnBound (tariff r (pacedBudget r) L) n m k P 1 ∧
  t.map (Option.map interpret) = marked l ∧
  ∃ u : Run n m g (r L+1), t.map (Option.map (finiteGate b)) = marked u ∧
    (∀ {β : Type} (receive : β → Option (Gate (Board.Extra n m g L r)) → β) (v : β),
      B.pacedPeriodic hn R b (fun x y => receive x (y.map fun j => (Rotation.read j).gate)) v q k =
        (marked u).foldl receive v) ∧
    (∀ i ≤ k*(R+1), ∀ {β : Type} (receive : β → Option (Gate (Board.Extra n m g L r)) → β) (v : β),
      B.pacedAtCut hn R b (fun x y => receive x (y.map fun j => (Rotation.read j).gate)) v q i =
        (marked (u.take i)).foldl receive v) ∧
    Encoded b (charge r L) u ∧ Edits (unitError b) l u ∧
    u.word.length = (B.log 0 input).length + k*(R+1) ∧
    Distinct k R u ∧ RunSpec P B.mode ε gaps G u ∧
      ∀ v, Edits (unitError b) u v → Distinct k R v ∧ RunSpec P B.mode ε gaps G v

theorem PacedBatch.generate (x : PacedBatch P h a k R ε B hn q)
    (hi : FinalTime.Instance P n m C 1 ε) (hL : budgetLog n m 1 ε ≤ L)
    (hK : k ≤ 2^L) (hR : R+1 ≤ n) (ht : (k:ℝ)*h = 1) :
    Periodic P h a k R ε B hn q := by
  let gaps := repeatBlock (cluster h a R) k
  let G := returnBound (pacedBudget r L) n m k P 1
  let u := operationBits (pacedBudget r) L
  let l := repeated B hn q k R h a
  have hc := x.exact.2.2.1
  have h₀ : CleanReturns (recordCode m g) B.mode P ε l :=
    Timeline.Along.imp hc (fun _ _ h => h.weaken (by linarith [hi.accuracy]))
  have hr : Reserved P B.mode ε (unitError u) (charge r L) l := by
    refine ⟨repeated_printable B hn q k R h a,(unitError_pos _).le,_,hc,?_⟩
    have hx := FinalTime.cumulative_error hi hL
      (x.exact.2.1.trans (size_bounds hi hL hK (pacedBudget r)).2)
    change _ + _ * operationError (pacedBudget r) L ≤ _
    unfold l
    linarith
  have hs₀ : RunSpec P B.mode ε gaps G l :=
    ⟨x.exact.1,x.exact.2.1,h₀,h₀.reduced,h₀.certified⟩
  have ha := B.paced_admitted hn R (List.replicate k q)
  have he : (B.pacedSymbols hn R (List.replicate k q)).map (Option.map interpret) = marked l :=
    B.paced_symbols_eq hn h a R _
  obtain ⟨y,hy,hen,hed⟩ := render_marked (u+1) he ha
  have h₂ : unitError (u+1) + unitError (u+1) ≤ unitError u := by
    rw [unitError,unitError,pow_succ]
    field_simp
    linarith
  have h₁ := (le_add_of_nonneg_right (unitError_pos _).le).trans h₂
  have hpos := nonempty_edits hed x.positive
  have hgap := hed.gaps.trans x.exact.1
  refine ⟨x,x.total hR ht,he,y,hy,?_,?_,hen,hed,hed.word.length.trans x.count,
    distinct_of_gaps hgap hpos,hr.correct hs₀ (hed.mono h₁),fun v hv =>
      ⟨distinct_of_gaps (hv.gaps.trans hgap) (nonempty_edits hv hpos),
        hr.correct hs₀ ((hed.trans hv).mono h₂)⟩⟩
  · intro β receive v
    exact (B.paced_periodic_physical hn R (u+1) receive v q k).trans
      (congrArg (fun t => t.foldl receive v) hy)
  intro i hi β receive v
  have hj := periods_le hi
  have hh := Trace.cut _ (B.paced_initial hn R hj q) (B.paced_symbols_take hn h a R hj q) hy hed
  rw [B.pacedAtCut_eq,B.paced_periodic_physical,hh,hold_eq,List.take_take,
    min_eq_left (covers i R)]

end CoulombDynamics.Uniform.Clock.Cluster
