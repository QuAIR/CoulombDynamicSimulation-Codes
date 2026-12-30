module

public import CoulombDynamics.Uniform.Stream.ClockSync
public import CoulombDynamics.Uniform.Stream.ClockRead

/-!
# A common generator for all signed output-time packets

Once the dimensions and the precision are fixed, the only numerical
data required by the clock are the laboratory provider, one prefactor,
and the incoming pair of signed words. All lengths and all proofs
mentioning real times occur in the specification.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming
open Workspace.Free (axisCost axisCost_le)

variable {n m g C L : ℕ} {P : Parameters} {ε : ℝ} {r : Overhead}
    {hm : 1 ≤ m} {gaps : List ℝ} {pos : ∀ h ∈ gaps, 0 < h}
    {F : MarkedProvider n m g C L r}

def TaggedReadout (P : Parameters) (ε : ℝ) (hm : 1 ≤ m) (gaps : List ℝ)
    (pos : ∀ h ∈ gaps, 0 < h) (F : MarkedProvider n m g C L r) : Prop :=
  let a := Nat.clog 2 gaps.length
  ∃ (room : 4*axisCost m + (4*L+25) ≤ charge r L) (size : a ≤ L)
    (ht : gaps.sum ≤ (2:ℝ)^L),
  ∀ s : ∀ h : ℝ, Supply P h, ∀ mode : Picture,
    let f := ((s gaps.sum).sample (L+7)).prefactor
    let B : Board n m g C L a r := ⟨hm,room,size,mode,f.code,F⟩
    let input := packets C a s gaps pos ht
    ∃ l k, B.Agreement P ε gaps input l k

theorem tagged_by_le (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ha : P.Admissible n C) (he : 0 < ε) (he' : ε < 1/2)
    (gaps : List ℝ) (pos : ∀ h ∈ gaps, 0 < h) (hk : 1 ≤ gaps.length)
    {F : MarkedProvider n m g C L r} (hL : outputLog n m gaps.sum (ε/2) gaps.length ≤ L)
    (hF : Valid P gaps.sum (ε/2/gaps.length/3) F.base) :
    TaggedReadout P ε hm gaps pos F := by
  let a := Nat.clog 2 gaps.length
  have hsize : a ≤ L := by unfold outputLog at hL; unfold a; omega
  have hi : FinalTime.Instance P n m C gaps.sum ε :=
    ⟨ha,hn,hm,List.sum_nonneg (fun h hh => (pos h hh).le),he,he'⟩
  have hl : budgetLog n m gaps.sum ε ≤ L := (log_mono n m hi.time le_rfl
    (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ ε)).trans (by unfold outputLog at hL; omega)
  have ht : gaps.sum ≤ (2:ℝ)^L :=
    (by linarith : gaps.sum ≤ 1+gaps.sum).trans
      (hi.scale.2.2.1.trans (pow_le_pow_right₀ (by norm_num) hl))
  have hc : 4*axisCost m+(4*L+25) ≤ charge r L := by
    have := axisCost_le hn hm hi.time he (by linarith) hl
    rw [charge_eq,overhead_apply]
    omega
  refine ⟨hc,hsize,ht,?_⟩
  intro s mode
  let f := ((s gaps.sum).sample (L+7)).prefactor
  let B : Board n m g C L a r := ⟨hm,hc,hsize,mode,f.code,F⟩
  obtain ⟨l,h,hr,hs,ht',_⟩ := streamed_by_le hn hm ha he he' gaps pos hk hL hF s mode
  exact ⟨l,B.agreement hn f rfl (B.requests_eq s gaps pos ht) (schedule_delays _ _ _ _ _)
    h.pass hr hs ht'⟩

theorem tagged_by (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ha : P.Admissible n C) (he : 0 < ε) (he' : ε < 1/2)
    (gaps : List ℝ) (pos : ∀ h ∈ gaps, 0 < h) (hk : 1 ≤ gaps.length)
    {F : MarkedProvider n m g C L r} (hL : L = outputLog n m gaps.sum (ε/2) gaps.length)
    (hF : Valid P gaps.sum (ε/2/gaps.length/3) F.base) :
    TaggedReadout P ε hm gaps pos F :=
  tagged_by_le (F:=F) hn hm ha he he' gaps pos hk hL.ge hF

theorem TaggedReadout.finite_of_supply (h : TaggedReadout P ε hm gaps pos F)
    (s : ∀ t : ℝ, Supply P t) (mode : Picture) :
    FiniteProgram P n m g mode ε gaps (r L) (overhead r) (charge r) L := by
  obtain ⟨_,_,_,hh⟩ := h
  obtain ⟨_,_,hx⟩ := hh s mode
  exact hx.1.finite

theorem TaggedReadout.finite (h : TaggedReadout P ε hm gaps pos F) (mode : Picture) :
    FiniteProgram P n m g mode ε gaps (r L) (overhead r) (charge r) L :=
  h.finite_of_supply (witness P) mode

end CoulombDynamics.Uniform.Clock
