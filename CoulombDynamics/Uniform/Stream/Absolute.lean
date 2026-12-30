module

public import CoulombDynamics.Uniform.Stream.Stamp
public import CoulombDynamics.Endpoints.Maker.PacedReadout

/-!
# The same event stream for absolute output times
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Stream.Cursor

open CoulombDynamics.Frame (DyadicSample physicalPrefactor)
open Workspace.Free (axisCost)

variable {n m g C L a K : ℕ} {P : Parameters} {r : Overhead}
    {T ε : ℝ} {gaps : List ℝ}

/-- No promise about ties, monotonicity of rounded values, or
consistency of the observed differences is needed. -/
theorem Board.timestamps (B : Board n m g C L a r)
    (hi : FinalTime.Instance P n m C gaps.sum ε)
    (hk : 1 ≤ gaps.length) (hK : gaps.length ≤ 2^a)
    (hL : outputLog n m gaps.sum (ε/2/2) gaps.length ≤ L)
    (hF : Valid P gaps.sum (ε/2/2/gaps.length/3) B.provider.base)
    (f : DyadicSample (L+7) (physicalPrefactor P)) (hf : B.code = f.code)
    (pos : ∀ v ∈ gaps, 0 < v) {u : List Stamp} (hu : Stamp.Names C L a 0 gaps u) :
    B.Finished hi.electrons P ε gaps (Stamp.packetsFrom C L a Stamp.zero u) := by
  have he := hi.accuracy
  have hi' : FinalTime.Instance P n m C gaps.sum (ε/2) :=
    ⟨hi.admissible,hi.electrons,hi.cutoff,hi.time,by linarith,by linarith [hi.tol]⟩
  obtain ⟨hl,_,ht,_⟩ := room_at r hi hL
  obtain ⟨d,hg,hp⟩ := Stamp.observations (Stamp.initial _ _ _) hu pos
    (fun _ hv => (time_le_sum gaps pos hv).trans ht)
  have hd : d.length = gaps.length := by rw [← hg,List.length_map]
  obtain ⟨l,k,ha⟩ := B.observations hi' hk hK hL hF f hf d hd (congrArg List.sum hg)
  rw [hg,hp] at ha
  exact ha.finished hi hl (hK.trans (Nat.pow_le_pow_right (by decide) B.size))
    ((Stamp.length _ _ _ _ _).trans (Stamp.names_length hu))

/-- All physical data except the absolute time packets are fixed before
choosing a schedule or a picture. Each packet is consumed in order. -/
def AbsoluteReadout (hi : FinalTime.Instance P n m C T ε) (K : ℕ)
    (s : Supply P T) (F : MarkedProvider n m g C L r) : Prop :=
  let a := Nat.clog 2 K
  ∃ (room : 4*axisCost m + (4*L+25) ≤ charge r L) (size : a ≤ L),
    ∀ gaps : List ℝ, gaps.sum = T → gaps.length = K → (∀ t ∈ gaps, 0 < t) →
    ∀ u, Stamp.Names C L a 0 gaps u →
      (∀ x ∈ u, Stamp.Sized C L a x) ∧ ∀ mode : Picture,
      let f := (s.sample (L+7)).prefactor
      let B : Board n m g C L a r := ⟨hi.cutoff,room,size,mode,f.code,F⟩
      B.Finished hi.electrons P ε gaps (Stamp.packetsFrom C L a Stamp.zero u)

theorem absolute_outputs (gen : FinalTime.Maker.Fermions g C r)
    (hi : FinalTime.Instance P n m C T ε)
    (hK : 1 ≤ K) (s : Supply P T) (e : ∀ i, DyadicSample i ε) :
    let h := halfSample e
    ∃ j, Stop (fun i => (h i).code) j ∧ j ≤ budgetLog n m T (ε/2)+3 ∧
    let L := gateLog n m K s h j
    L ≤ outputLog n m T ε K+5 ∧
    ∃ F : MarkedProvider n m g C L (allKeys r), AbsoluteReadout hi K s F := by
  intro h
  have he := hi.accuracy
  have hi' : FinalTime.Instance P n m C T (ε/2) :=
    ⟨hi.admissible,hi.electrons,hi.cutoff,hi.time,by linarith,by linarith [hi.tol]⟩
  obtain ⟨j,k,hj,hj',_,hk,hL,hu,hF,_⟩ := calibrated gen hi' hK s h
  obtain ⟨_,size,ht,room⟩ := room_at (allKeys r) hi hL
  refine ⟨j,hj,hj',?_,readProvider gen hi' hK hL s h hk,room,size,?_⟩
  · have := outputLog_half n m K T ε
    omega
  intro gaps hs hl pos u huv
  refine ⟨huv.sized pos le_rfl (by rwa [zero_add,hs]),?_⟩
  intro mode f B
  have hi₀ : FinalTime.Instance P n m C gaps.sum ε := by rwa [hs]
  apply B.timestamps hi₀ (by omega) _ _ _ f rfl pos huv
  · rw [hl]
    exact Nat.le_pow_clog (by decide) _
  · rwa [hs,hl]
  rw [hs,hl]
  exact hF

end CoulombDynamics.Uniform.Clock
