module

public import CoulombDynamics.Endpoints.Maker.Clock
public import CoulombDynamics.Uniform.DivideSample
public import CoulombDynamics.Returns.Robust

/-!
# Calibrating all output subroutines from the original tolerance
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open CoulombDynamics.FinalTime

open Execution Model Returns FinalTime.Maker
open CoulombDynamics.Frame (DyadicSample)

variable {n m g C L k K : ℕ} {P : Parameters} {T ε : ℝ} {r : Overhead}

def gateLog (n m K : ℕ) (s : Supply P T) (e : ∀ i, DyadicSample i ε) (k : ℕ) :=
  readIndex n m s e k + Nat.clog 2 K + 3

theorem gateLog_range (hi : FinalTime.Instance P n m C T ε) (K : ℕ)
    (s : Supply P T) (e : ∀ i, DyadicSample i ε) (hk : Stop (fun i => (e i).code) k) :
    outputLog n m T (ε/2) K ≤ gateLog n m K s e k ∧
      gateLog n m K s e k ≤ outputLog n m T ε K + 4 := by
  obtain ⟨h₁,h₂⟩ := readIndex_spec n m hi.time hi.accuracy s e hk
  have h := outputLog_half n m K T ε
  unfold gateLog
  unfold outputLog at h ⊢
  omega

def outAnswers (hK : 1 ≤ K) (e : ∀ i, DyadicSample i ε) (i : ℕ) :
    DyadicSample i (ε/2/K/3) := (e i).perOutput hK

theorem segmentInstance (hi : FinalTime.Instance P n m C T ε) (hK : 1 ≤ K) :
    FinalTime.Instance P n m C T (ε/2/K/3) := by
  have he := hi.accuracy
  obtain ⟨hd,hd'⟩ := per_cut hK (by linarith : 0 < ε/2) (by linarith [hi.tol])
  exact ⟨hi.admissible,hi.electrons,hi.cutoff,hi.time,by linarith,by linarith⟩

theorem segmentLog (n m : ℕ) (ht : 0 ≤ T) (he : 0 < ε)
    (hK : 1 ≤ K) (hL : outputLog n m T (ε/2) K ≤ L) :
    budgetLog n m T (ε/2/K/3) ≤ L :=
  (outputLog_sufficient n m ht (by linarith : 0 < ε/2) hK).trans hL

def readProvider (gen : Fermions g C r) (hi : FinalTime.Instance P n m C T ε)
    (hK : 1 ≤ K) (hL : outputLog n m T (ε/2) K ≤ L)
    (s : Supply P T) (e : ∀ i, DyadicSample i ε)
    (hk : Stop (fun i => (outAnswers hK e i).code) k) :
    MarkedProvider n m g C L (allKeys r) :=
  provider gen (segmentInstance hi hK) (segmentLog n m hi.time hi.accuracy hK hL)
    s (outAnswers hK e) hk

theorem readProvider_valid (gen : Fermions g C r) (hi : FinalTime.Instance P n m C T ε)
    (hK : 1 ≤ K) (hL : outputLog n m T (ε/2) K ≤ L)
    (s : Supply P T) (e : ∀ i, DyadicSample i ε)
    (hk : Stop (fun i => (outAnswers hK e i).code) k) :
    Valid P T (ε/2/K/3) (readProvider gen hi hK hL s e hk).base :=
  provider_valid gen (segmentInstance hi hK) (segmentLog n m hi.time hi.accuracy hK hL)
    s (outAnswers hK e) hk

theorem outputStop (hi : FinalTime.Instance P n m C T ε)
    (hK : 1 ≤ K) (e : ∀ i, DyadicSample i ε) :
    ∃ k, Stop (fun i => (outAnswers hK e i).code) k ∧ k ≤ outputLog n m T (ε/2) K + 3 := by
  have hd := segmentInstance hi hK
  obtain ⟨i,h,h'⟩ := terminating (outAnswers hK e) hi.electrons hi.cutoff hi.time hd.accuracy hd.le_one
  exact ⟨i,h,h'.trans (Nat.add_le_add_right (segmentLog n m hi.time hi.accuracy hK le_rfl) _)⟩

end CoulombDynamics.Uniform.Clock
