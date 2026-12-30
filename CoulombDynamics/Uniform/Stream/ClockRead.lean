module

public import CoulombDynamics.Uniform.Stream.ClockPorts
public import CoulombDynamics.Uniform.Stream.ClockReturn

/-!
# Prescribed outputs with a finite-key laboratory generator

The provider is fixed before the scalar answers and before the choice
of picture. The reader takes two integers for each gap, and uses a
single prefactor for all the free rotations. Its output on every
prefix agrees with the corresponding initial portion of the certified
timeline.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model FinalTime.Builder Returns Returns.Streaming

variable {n m g C L : ℕ} {P : Parameters} {ε : ℝ} {r : Overhead}

def Readout (P : Parameters) (ε : ℝ) (hm : 1 ≤ m) (gaps : List ℝ)
    (pos : ∀ h ∈ gaps, 0 < h) (F : Provider n m g C L r) : Prop :=
  let a := Nat.clog 2 gaps.length
  let G := returnBound (overhead r L) n m gaps.length P gaps.sum
  let tol := FinalTime.operationError (overhead r) L
  ∀ s : ∀ h : ℝ, Supply P h, ∀ mode : Picture,
    let f := ((s gaps.sum).sample (L+7)).prefactor
    let D := driver n g hm L a r f.code mode
    let items := schedule L a gaps pos s
    ∃ l : Run n m g (r L),
      Executed D (consult F s) P mode ε items l ∧
      RunSpec P mode ε gaps G l ∧ Reserved P mode ε tol (charge r L) l ∧
      Traffic P gaps.length gaps.sum (overhead r) (charge r) L l ∧
      (∀ (i : ℕ) {β : Type} (consume : β → Option (Gate (Register n m g (r L))) → β) (u : β),
        feedPorts D F (updateEvent consume) u ((gaps.map (query C L a s)).take i) =
          (marked (l.take i)).foldl consume u) ∧
      ∀ q : Approximation tol, RunSpec P mode ε gaps G (l.replace q) ∧
        Traffic P gaps.length gaps.sum (overhead r) (charge r) L (l.replace q)

theorem streamed_by_le (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ha : P.Admissible n C) (he : 0 < ε) (he' : ε < 1/2)
    (gaps : List ℝ) (pos : ∀ h ∈ gaps, 0 < h) (hk : 1 ≤ gaps.length)
    {F : Provider n m g C L r} (hL : outputLog n m gaps.sum (ε/2) gaps.length ≤ L)
    (hF : Valid P gaps.sum (ε/2/gaps.length/3) F) :
    Readout P ε hm gaps pos F := by
  let a := Nat.clog 2 gaps.length
  have hi : FinalTime.Instance P n m C gaps.sum ε :=
    ⟨ha,hn,hm,List.sum_nonneg (fun h hh => (pos h hh).le),he,he'⟩
  have hl : budgetLog n m gaps.sum ε ≤ L := (log_mono n m hi.time le_rfl
    (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ ε)).trans (by unfold outputLog at hL; omega)
  have hk' : gaps.length ≤ 2^L := (Nat.le_pow_clog (b:=2) (by decide) gaps.length).trans
    (Nat.pow_le_pow_right (by decide) (by unfold outputLog at hL; omega))
  have ht' : gaps.sum ≤ (2:ℝ)^L :=
    (by linarith : gaps.sum ≤ 1+gaps.sum).trans
      (hi.scale.2.2.1.trans (pow_le_pow_right₀ (by norm_num) hl))
  intro s mode
  obtain ⟨hcall,hsrc⟩ := hF.consult_le hi hk hL s
  have ht : elapsed (schedule L a gaps pos s) = gaps.sum := by rw [elapsed,schedule_delays]
  have hu : (schedule L a gaps pos s).length = gaps.length := by simp [schedule]
  obtain ⟨l,h⟩ := pass_le hi hk (Nat.le_pow_clog (b:=2) (by decide) gaps.length)
    hL (consult F s) hcall ((s gaps.sum).sample (L+7)).prefactor mode _ ht hu
  have hr := h.exact
  rw [schedule_delays,ht,hu] at hr
  have hx := h.pass.emit hn
  rw [ht,hu] at hx
  refine ⟨l,h,hr,⟨h.pass.sources (source _ _ ht hsrc),by unfold FinalTime.operationError; positivity,
    ε/2,h.reserve⟩,hx.traffic hi hl hk hk',?_,?_⟩
  · exact fun i _ consume u => h.pass.from_ports s gaps pos ht' i consume u
  intro q
  have hs := h.stable q
  rw [ht,hu,schedule_delays] at hs
  exact ⟨hs,(hx.replace q).traffic hi hl hk hk'⟩

theorem streamed_by (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ha : P.Admissible n C) (he : 0 < ε) (he' : ε < 1/2)
    (gaps : List ℝ) (pos : ∀ h ∈ gaps, 0 < h) (hk : 1 ≤ gaps.length)
    {F : Provider n m g C L r} (hL : L = outputLog n m gaps.sum (ε/2) gaps.length)
    (hF : Valid P gaps.sum (ε/2/gaps.length/3) F) :
    Readout P ε hm gaps pos F :=
  streamed_by_le hn hm ha he he' gaps pos hk hL.ge hF

theorem streamed_read (hs : FermionFamily g C r) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ha : P.Admissible n C) (he : 0 < ε) (he' : ε < 1/2)
    (gaps : List ℝ) (pos : ∀ h ∈ gaps, 0 < h) (hk : 1 ≤ gaps.length) :
    let L := outputLog n m gaps.sum (ε/2) gaps.length
    ∃ F : Provider n m g C L r, Valid P gaps.sum (ε/2/gaps.length/3) F ∧
      Readout P ε hm gaps pos F := by
  have ht := List.sum_nonneg (fun h hh => (pos h hh).le)
  have he₀ : 0 < ε/2 := by linarith
  obtain ⟨hd,hd'⟩ := per_cut hk he₀ (by linarith)
  obtain ⟨F,hF⟩ := exists_provider hs hn hm ha (by linarith : 0 < ε/2/gaps.length/3)
    (by linarith) (outputLog_sufficient n m ht he₀ hk)
  exact ⟨F,hF,streamed_by hn hm ha he he' gaps pos hk rfl hF⟩

end CoulombDynamics.Uniform.Clock
