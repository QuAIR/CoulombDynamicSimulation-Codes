module

public import CoulombDynamics.Endpoints.Maker.Readout
public import CoulombDynamics.Endpoints.Maker.Circuits
public import CoulombDynamics.Uniform.Stream.ClockClustered

/-!
# A gate generator for the clustered cadence
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open CoulombDynamics.FinalTime

open Execution Model Returns Returns.Streaming Returns.Example FinalTime.Maker
open CoulombDynamics.Frame (DyadicSample)

variable {s g C : ℕ} {P : Parameters} {ε : ℝ} {r : Overhead}

/-- One provider per accuracy code is enough for all periods and all
subsequent ticks in both pictures. -/
theorem clusterGenerator (gen : Fermions g C r) (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε < 1/2)
    (hclose : constant C/(s:ℝ)^6 ≤ ε/4) (sup : Supply P 1)
    (e : ∀ i, DyadicSample i ε) (L : ℕ) (hL : clusterLog s ε ≤ L) :
    ∃ F : MarkedProvider (s^6) (s^11) g C L (allKeys r),
      Valid P 1 (ε/2/(↑(s^12:ℕ):ℝ)/3) F.base ∧ ClusteredAt P s ε F ∧
      ∃ (k : ℕ) (hk : Stop (fun i => (outAnswers (K:=s^12) (Nat.succ_le_of_lt (by positivity)) e i).code) k),
        k ≤ clusterLog s ε + 3 ∧
        let hi : FinalTime.Instance P (s^6) (s^11) C 1 ε :=
          ⟨ha,Nat.succ_le_of_lt (by positivity),Nat.succ_le_of_lt (by positivity),zero_le_one,he,he'⟩
        F = readProvider gen hi (K:=s^12) (Nat.succ_le_of_lt (by positivity)) hL sup e hk := by
  have hn : 1 ≤ s^6 := Nat.succ_le_of_lt (by positivity)
  have hm : 1 ≤ s^11 := Nat.succ_le_of_lt (by positivity)
  have hK : 1 ≤ s^12 := Nat.succ_le_of_lt (by positivity)
  have hi : FinalTime.Instance P (s^6) (s^11) C 1 ε := ⟨ha,hn,hm,zero_le_one,he,he'⟩
  obtain ⟨k,hk,hk'⟩ := outputStop hi hK e
  let F := readProvider gen hi hK hL sup e hk
  have hF := readProvider_valid gen hi hK hL sup e hk
  exact ⟨F,hF,clustered_by_le (F:=F) hs hp ha he he' hclose hL hF,k,hk,hk',rfl⟩

theorem clustered (gen : Fermions g C r) (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε < 1/2)
    (hclose : constant C/(s:ℝ)^6 ≤ ε/4) (mode : Picture) :
    Separated P s g mode ε (allKeys r) := by
  obtain ⟨F,_,h,_⟩ := clusterGenerator gen hs hp ha he he' hclose (witness P 1)
    (fun i => DyadicSample.ofFloor i ε) _ le_rfl
  exact h.separated hs hp mode

theorem overheadFamily (gen : Fermions g C r) : Builder.FermionFamily g C (allKeys r) := by
  intro n m p T ε hi
  apply (gen.steps n m p T ε hi).mono hi.time
  rw [allKeys,FinalTime.guardedRate,Overhead.subst_apply,Overhead.subst_apply]
  apply r.monotone
  change budgetLog n m T ε+3 ≤ 2*budgetLog n m T ε+6
  omega

end CoulombDynamics.Uniform.Clock
