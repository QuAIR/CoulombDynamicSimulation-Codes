module

public import CoulombDynamics.Uniform.Stream.PacedRate
public import CoulombDynamics.Endpoints.Maker.Generators

/-!
# A common finite dispatcher at arbitrary return times
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Stream.Cursor

open Rotation FinalTime.Maker
open Workspace.Free (axisCost)
open CoulombDynamics.Frame (DyadicSample unitError)

variable {n m g C K L : ℕ} {P : Parameters} {r : Overhead}
    {T ε : ℝ} {gaps : List ℝ}

/-- The controller bills the exact dispatched word. Prefixes are taken
at the packet boundaries, including after local approximations. -/
def Board.Finished {a : ℕ} (B : Board n m g C L a r) (hn : 1 ≤ n)
    (P : Parameters) (ε : ℝ) (gaps : List ℝ) (p : List (Packet C L a)) : Prop :=
  let b := paceBits r L
  let G := returnBound (portFee r L) n m gaps.length P gaps.sum
  let u := B.pacedRun hn b p gaps
  B.Priced P gaps p ∧
  (B.pacedCost p:ℝ) ≤ returnBound (paceFee r L) n m gaps.length P gaps.sum ∧
  (∀ i, Timeline.word (u.take i) = B.pacedWord hn b (p.take i)) ∧
  (∀ {β : Type} (receive : β → Entry (Board.W n m g L r) b → β) (z : β),
    B.pacedIssue hn b receive z p = (B.pacedTape hn b p).foldl receive z) ∧
  RunSpec P B.mode ε gaps G u ∧
  ∀ j, Edits (unitError b) u j → RunSpec P B.mode ε gaps G j

theorem Board.Agreement.finished {a : ℕ} {B : Board n m g C L a r}
    {l k : Run n m g (r L)} {p : List (Packet C L a)}
    (ha : B.Agreement P (ε/2) gaps p l k)
    (hi : FinalTime.Instance P n m C gaps.sum ε) (hL : budgetLog n m gaps.sum ε ≤ L)
    (hk : gaps.length ≤ 2^L) (hp : p.length = gaps.length) :
    B.Finished hi.electrons P ε gaps p := by
  let b := paceBits r L
  exact ⟨ha.2.1,ha.2.1.paced_total,B.paced_take hi.electrons b hp,
    fun {_} receive z => B.pacedIssue_eq hi.electrons b receive z p,
    ha.paced hi hL hk hp⟩

def PacedReadout (P : Parameters) (ε : ℝ) (hn : 1 ≤ n) (hm : 1 ≤ m) (gaps : List ℝ)
    (pos : ∀ h ∈ gaps, 0 < h) (F : MarkedProvider n m g C L r) : Prop :=
  let a := Nat.clog 2 gaps.length
  ∃ (room : 4*axisCost m + (4*L+25) ≤ charge r L) (size : a ≤ L)
    (ht : gaps.sum ≤ (2:ℝ)^L),
  ∀ s : ∀ h : ℝ, Supply P h, ∀ mode : Picture,
    let f := ((s gaps.sum).sample (L+7)).prefactor
    let B : Board n m g C L a r := ⟨hm,room,size,mode,f.code,F⟩
    let p := packets C a s gaps pos ht
    B.Finished hn P ε gaps p

theorem TaggedReadout.paced {F : MarkedProvider n m g C L r}
    {hm : 1 ≤ m} {pos : ∀ h ∈ gaps, 0 < h} (h : TaggedReadout P (ε/2) hm gaps pos F)
    (hi : FinalTime.Instance P n m C gaps.sum ε)
    (hL : budgetLog n m gaps.sum ε ≤ L) : PacedReadout P ε hi.electrons hm gaps pos F := by
  obtain ⟨room,size,ht,h⟩ := h
  refine ⟨room,size,ht,?_⟩
  intro s mode f B p
  obtain ⟨l,k,ha⟩ := h s mode
  have hp : p.length = gaps.length := by simp [p,packets]
  have hk := (Nat.le_pow_clog (b:=2) (by decide) gaps.length).trans
    (Nat.pow_le_pow_right (by decide) size)
  exact ha.finished hi hL hk hp

def halfSample (e : ∀ i, DyadicSample i ε) (i : ℕ) : DyadicSample i (ε/2) := by
  simpa only [Nat.cast_ofNat] using (e i).divideBy (d:=2) (by decide)

/-- A single provider is fixed before either the gaps or picture is
specified. The numerical upper bound is read from the original input. -/
theorem paced_outputs (gen : Fermions g C r) (hi : FinalTime.Instance P n m C T ε)
    (hK : 1 ≤ K) (s : Supply P T) (e : ∀ i, DyadicSample i ε) :
    let h := halfSample e
    ∃ j, Stop (fun i => (h i).code) j ∧ j ≤ budgetLog n m T (ε/2)+3 ∧
    let L := gateLog n m K s h j
    L ≤ outputLog n m T ε K+5 ∧
    ∃ F : MarkedProvider n m g C L (allKeys r),
      ∀ gaps : List ℝ, gaps.sum = T → gaps.length = K →
        ∀ pos : ∀ t ∈ gaps, 0 < t, PacedReadout P ε hi.electrons hi.cutoff gaps pos F := by
  intro h
  have ha := hi.accuracy
  have hi' : FinalTime.Instance P n m C T (ε/2) :=
    ⟨hi.admissible,hi.electrons,hi.cutoff,hi.time,by linarith,by linarith [hi.tol]⟩
  obtain ⟨j,k,hj,hj',_,hk,hL,hu,_,hf⟩ := calibrated gen hi' hK s h
  refine ⟨j,hj,hj',?_,readProvider gen hi' hK hL s h hk,?_⟩
  · have := outputLog_half n m K T ε
    omega
  intro gaps ht hs pos
  apply (hf gaps ht hs pos).paced (by rwa [ht])
  rw [ht]
  exact (log_mono _ _ hi.time le_rfl (by positivity) (by linarith : ε/2/2 ≤ ε)).trans
    (le_trans (by unfold outputLog; omega : _ ≤ outputLog n m T (ε/2/2) K) hL)

end CoulombDynamics.Uniform.Clock
