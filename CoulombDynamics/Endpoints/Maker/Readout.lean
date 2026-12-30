module

public import CoulombDynamics.Endpoints.Maker.Provider
public import CoulombDynamics.Uniform.Stream.ClockCeiling

/-!
# The provider is uniform in the placement of the cuts
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open CoulombDynamics.FinalTime

open Execution Model Returns Returns.Streaming FinalTime.Maker
open CoulombDynamics.Frame (DyadicSample)

variable {n m g C L k K : ℕ} {P : Parameters} {T ε : ℝ} {r : Overhead}

/-- The provider is chosen once, before the list of positive gaps or the
picture. It receives one key at a time. -/
theorem readout (gen : Fermions g C r) (hi : FinalTime.Instance P n m C T ε)
    (hK : 1 ≤ K) (hL : outputLog n m T (ε/2) K ≤ L)
    (s : Supply P T) (e : ∀ i, DyadicSample i ε)
    (hk : Stop (fun i => (outAnswers hK e i).code) k) :
    let F := readProvider gen hi hK hL s e hk
    ∀ gaps : List ℝ, gaps.sum = T → gaps.length = K →
      ∀ pos : ∀ h ∈ gaps, 0 < h, TaggedReadout P ε hi.cutoff gaps pos F := by
  intro F gaps ht hlen pos
  refine tagged_by_le hi.electrons hi.cutoff hi.admissible hi.accuracy hi.tol gaps pos
    (by omega) ?_ ?_
  · rwa [ht,hlen]
  rw [ht,hlen]
  exact readProvider_valid gen hi hK hL s e hk

/-- All control words are obtained from signed finite answers. The
two stopping times refer to two scans of the same accuracy input. -/
theorem calibrated (gen : Fermions g C r) (hi : FinalTime.Instance P n m C T ε)
    (hK : 1 ≤ K) (s : Supply P T) (e : ∀ i, DyadicSample i ε) :
    ∃ j k, Stop (fun i => (e i).code) j ∧ j ≤ budgetLog n m T ε + 3 ∧
      k ≤ outputLog n m T (ε/2) K + 3 ∧
      ∃ hk : Stop (fun i => (outAnswers hK e i).code) k,
      let L := gateLog n m K s e j
      ∃ hL : outputLog n m T (ε/2) K ≤ L, L ≤ outputLog n m T ε K + 4 ∧
        let F := readProvider gen hi hK hL s e hk
        Valid P T (ε/2/K/3) F.base ∧
        ∀ gaps : List ℝ, gaps.sum = T → gaps.length = K →
          ∀ pos : ∀ h ∈ gaps, 0 < h, TaggedReadout P ε hi.cutoff gaps pos F := by
  obtain ⟨j,hj,hj'⟩ := terminating e hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  obtain ⟨k,hk,hk'⟩ := outputStop hi hK e
  obtain ⟨hL,hu⟩ := gateLog_range hi K s e hj
  exact ⟨j,k,hj,hj',hk',hk,hL,hu,readProvider_valid gen hi hK hL s e hk,
    readout gen hi hK hL s e hk⟩

theorem finite (gen : Fermions g C r) (hi : FinalTime.Instance P n m C T ε)
    (hK : 1 ≤ K) (s : Supply P T) (e : ∀ i, DyadicSample i ε)
    (gaps : List ℝ) (ht : gaps.sum = T) (hlen : gaps.length = K)
    (pos : ∀ h ∈ gaps, 0 < h) (b : Picture) :
    let L := outputLog n m T (ε/2) K
    let v := allKeys r
    Streaming.FiniteProgram P n m g b ε gaps (v L) (overhead v) (Streaming.charge v) L := by
  obtain ⟨k,hk,_⟩ := outputStop hi hK e
  exact (readout gen hi hK le_rfl s e hk gaps ht hlen pos).finite b

end CoulombDynamics.Uniform.Clock
