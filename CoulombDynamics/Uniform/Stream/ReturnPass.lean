module

public import CoulombDynamics.Uniform.Stream.ClockFees
public import CoulombDynamics.Uniform.Stream.InputRows

/-!
# Joint accounting for return times and once-only input sweeps
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Board

open Execution Model Rotation Returns Returns.Streaming Stream.Cursor

open Preparation
open Workspace.Borrow.Listing.InPlace (directoryFactor)

variable {n m g L C a : ℕ} {r : Overhead} {P : Parameters} {ε : ℝ}
    {u : List Stamp} {gaps : List ℝ} (B : Board n m g C L a r) (hn : 1 ≤ n)

def setupLine : W n m g L r := Paced.first hn B.hm

def slotWord : Program (W n m g L r) :=
  Rotation.run (blank (B.setupLine hn) (paceBits r L) (slots C n))

def stream (u : List Stamp) (gaps : List ℝ) : Run n m g (r L) :=
  passes (B.slotWord hn) (B.pacedRun hn (paceBits r L) (Stamp.packetsFrom C L a Stamp.zero u) gaps)

/-- Start and finish the input passes only once, even for schedules
with many returns. Neither pass needs a second copy of the stream. -/
def service {β : Type} (receive : β → Entry (W n m g L r) (paceBits r L) → β)
    (z : β) (u : List Stamp) : β :=
  let i := B.setupLine hn
  let y := spend i receive (slots C n) z
  spend i receive (slots C n) (B.stampedIssue hn (paceBits r L) receive y u)

def serviceTape (u : List Stamp) :=
  Preparation.surround (B.setupLine hn) (slots C n)
    (B.pacedTape hn (paceBits r L) (Stamp.packetsFrom C L a Stamp.zero u))

theorem service_eq (hu : ∀ x ∈ u, Stamp.Sized C L a x)
    {β : Type} (receive : β → Entry (W n m g L r) (paceBits r L) → β) (z : β) :
    B.service hn receive z u = (B.serviceTape hn u).foldl receive z := by
  let p := Stamp.packetsFrom C L a Stamp.zero u
  have hl : p.length = u.length := Stamp.length _ _ _ _ _
  have h (x : β) : B.stampedIssue hn (paceBits r L) receive x u =
      (B.pacedTape hn (paceBits r L) p).foldl receive x := by
    have h := B.stampedIssue_eq hn (paceBits r L) hu u.length receive x
    rw [List.take_length,List.take_of_length_le hl.le,B.pacedIssue_eq] at h
    exact h
  exact serve (f:=fun x => B.stampedIssue hn (paceBits r L) receive x u)
    (B.setupLine hn) receive h _ _

theorem stream_eq (hu : u.length = gaps.length) (hk : 1 ≤ gaps.length) :
    (B.stream hn u gaps).word = Rotation.run (B.serviceTape hn u) ∧
      ∀ i, 0 < i → i < gaps.length →
        Timeline.word ((B.stream hn u gaps).take i) =
          B.slotWord hn ++ B.pacedWord hn (paceBits r L)
            ((Stamp.packetsFrom C L a Stamp.zero u).take i) := by
  let p := Stamp.packetsFrom C L a Stamp.zero u
  let l := B.pacedRun hn (paceBits r L) p gaps
  have hp : p.length = gaps.length := (Stamp.length _ _ _ _ _).trans hu
  have hl : l.length = gaps.length := (Timeline.length_gaps l).symm.trans
    (congrArg List.length (B.paced_gaps hn (paceBits r L) hp))
  have he : l ≠ [] := by
    intro h
    rw [h,List.length_nil] at hl
    omega
  constructor
  · rw [stream,passes_word _ _ he,B.paced_word hn _ hp,serviceTape,
      Preparation.surround,run_append,run_append]
    rfl
  intro i h₀ hi
  rw [stream,passes_take _ _ h₀ (hi.trans_eq hl.symm),B.paced_take hn _ hp]

/-- Program, timing, finite output, input scans and perturbation allowance
for exactly the same register and timeline. -/
def Prepared (P : Parameters) (ε : ℝ) (gaps : List ℝ) (u : List Stamp) : Prop :=
  let p := Stamp.packetsFrom C L a Stamp.zero u
  let s := B.stream hn u gaps
  let f := reserve C (portFee r)
  let G := returnBound (f L) n m gaps.length P gaps.sum
  B.Stamped hn P (ε/2) gaps u ∧
  slots C n < 2^(directoryFactor C+L) ∧
  (slots C n:ℝ) + B.stampedCost u + slots C n ≤
    returnBound (reserve C (stampedFee r) L) n m gaps.length P gaps.sum ∧
  (∀ {β : Type} (receive : β → Entry (W n m g L r) (paceBits r L) → β) (z : β),
    B.service hn receive z u = (B.serviceTape hn u).foldl receive z) ∧
  (∀ v, Meter.Bound (perVisit r v L) s.word.length (B.fees v p) ∧
    slots C n + B.stampedCost u + slots C n ≤ (B.fees v p).sum) ∧
  s.word = Rotation.run (B.serviceTape hn u) ∧
  (∀ i, 0 < i → i < gaps.length →
    Timeline.word (s.take i) = B.slotWord hn ++ B.pacedWord hn (paceBits r L) (p.take i)) ∧
  RunSpec P B.mode ε gaps G s ∧
  ∀ j, Edits (FinalTime.operationError f L) s j → RunSpec P B.mode ε gaps G j

theorem prepared (hi : FinalTime.Instance P n m C gaps.sum ε)
    (hj : budgetLog n m gaps.sum ε ≤ L) (hk : 1 ≤ gaps.length) (hK : gaps.length ≤ 2^L)
    (hl : u.length = gaps.length) (hu : ∀ x ∈ u, Stamp.Sized C L a x)
    (h : B.Stamped hn P (ε/2) gaps u) : B.Prepared hn P ε gaps u := by
  have hn' := hi.scale.1.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
  obtain ⟨hw,hiw⟩ := B.stream_eq hn hl hk
  refine ⟨h,slots_fit C hn',?_,fun {_} => B.service_eq hn hu,?_,hw,hiw,?_⟩
  · exact (add_le_add_left (add_le_add_right h.2.2.2.1 _) _).trans
      (returns_bound C n (stampedFee r) hk hi.time)
  · intro v
    constructor
    · rw [hw,run_length,serviceTape,Preparation.length,pacedTape_length]
      exact B.metered v h.1.1
    let p := Stamp.packetsFrom C L a Stamp.zero u
    have hp : p.length = u.length := Stamp.length _ _ _ _ _
    have hv := B.fees_cover (p:=p) v
    rw [hp] at hv
    rw [stampedCost,h.2.1]
    exact hv
  have he : Program.eval (B.slotWord hn) = 1 := blank_eval _ _ _
  have hs : (B.slotWord hn).length = slots C n := by
    rw [slotWord,run_length,blank,List.length_replicate]
  exact passes_spec hi hj hk hK hk he hs h.1.2.2.2.2.1

end CoulombDynamics.Uniform.Clock.Board
