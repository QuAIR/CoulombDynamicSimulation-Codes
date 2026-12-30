module

public import CoulombDynamics.Endpoints.PreparedReturns
public import CoulombDynamics.Uniform.Reading.Return

/-!
# A provider built at a fixed horizon also covers all shorter horizons
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming

open Workspace.Free (axisCost)

variable {n m g C J K : ℕ} {r : Overhead} {P : Parameters} {T V ν : ℝ}

theorem earlier (hi : FinalTime.Instance P n m C T ν) (hk : 1 ≤ K) (ht : T ≤ V)
    (hJ : outputLog n m V (ν/2/2/2) K ≤ J)
    {F : MarkedProvider n m g C J r}
    (hF : Valid P V (ν/2/2/2/K/3) F.base) :
    PreparedReadout hi K (witness P T) F := by
  obtain ⟨hi',h₁,_⟩ := Preparation.half_bounds hi
  have he := hi.accuracy
  have hJ' : outputLog n m T (ν/2/2/2) K ≤ J := by
    refine le_trans ?_ hJ
    unfold outputLog
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (log_mono _ _ hi.time ht (by positivity) le_rfl) _) _
  obtain ⟨hj,size,hmax,room⟩ := room_at r hi' hJ'
  refine with_passes (h:=hi') ?_ hk (h₁.trans hj)
  unfold AbsoluteReadout
  intro a
  refine ⟨room,size,?_⟩
  intro gaps hs hl pos u hu
  refine ⟨hu.sized pos le_rfl (by rwa [zero_add,hs]),?_⟩
  intro mode f B
  have hi₀ : FinalTime.Instance P n m C gaps.sum (ν/2) := by rwa [hs]
  apply B.timestamps hi₀ (by omega) _ _ _ f rfl pos hu
  · rw [hl]
    exact Nat.le_pow_clog (by decide) _
  · rwa [hs,hl]
  rw [hs,hl]
  exact fun i h => hF i (h.trans ht)

/-- Both the program and the positions of all the cuts are independent
of the real gaps after the signed timestamps have been given. -/
theorem Board.same_words {a : ℕ} {B : Board n m g C J a r} {hn : 1 ≤ n}
    {u : List Stamp} {s t : List ℝ} {Q : Parameters} {δ : ℝ}
    (hs : B.Prepared hn P ν s u) (ht : B.Prepared hn Q δ t u)
    (hl : s.length = t.length) (i : ℕ) :
    Timeline.word ((B.stream hn u s).take i) =
      Timeline.word ((B.stream hn u t).take i) := by
  obtain ⟨_,_,_,_,_,hw,hpre,h₁,_⟩ := hs
  obtain ⟨_,_,_,_,_,hw',hpre',h₂,_⟩ := ht
  by_cases h : i = 0
  · simp [h]
  by_cases hi : i < s.length
  · exact (hpre i (by omega) hi).trans (hpre' i (by omega) (by omega)).symm
  have he : (B.stream hn u s).length = s.length :=
    (Timeline.length_gaps _).symm.trans (congrArg List.length h₁.1)
  have he' : (B.stream hn u t).length = t.length :=
    (Timeline.length_gaps _).symm.trans (congrArg List.length h₂.1)
  rw [List.take_of_length_le (by omega : (B.stream hn u s).length ≤ i),
    List.take_of_length_le (by omega : (B.stream hn u t).length ≤ i),hw,hw']

end CoulombDynamics.Uniform.Clock
