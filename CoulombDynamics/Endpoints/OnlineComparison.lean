module

public import CoulombDynamics.Endpoints.Online
public import CoulombDynamics.Endpoints.Unbounded
public import CoulombDynamics.Uniform.Stream.PacedClustered

/-!
# Uniform and clustered clocks with an actual output at each visit
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Model Fermion

open Example CoulombDynamics.Uniform Uniform.Clock
open CoulombDynamics.Frame (DyadicSample)

variable {s g C : ℕ} {P : Parameters} {ε : ℝ} {r : Overhead}

/-- Read the identical accuracy and time inputs for both schedules.
The count for calibrating the clustered provider is the number of
periods. The clock inside each period still emits all of its cuts. -/
def OnlineClocks (hi : FinalTime.Instance P (s^6) (s^11) C 1 ε)
    (g : ℕ) (r : Overhead) (q : Supply P 1) (e : ∀ i, DyadicSample i ε) : Prop :=
  (∃ j, Stop (fun i => (halfSample e i).code) j ∧ j ≤ budgetLog (s^6) (s^11) 1 (ε/2)+3 ∧
    let L := gateLog (s^6) (s^11) (s^15) q (halfSample e) j
    L ≤ uniformLog s ε+5 ∧
    returnBound (portFee r L) (s^6) (s^11) (s^15) P 1 ≤ 2*(portFee r L:ℝ)*(s:ℝ)^21 ∧
    returnBound (stampedFee r L) (s^6) (s^11) (s^15) P 1 ≤ 2*(stampedFee r L:ℝ)*(s:ℝ)^21 ∧
    ∃ F : MarkedProvider (s^6) (s^11) g C L r, AbsoluteReadout hi (s^15) q F) ∧
  (∃ k, Stop (fun i => (e i).code) k ∧ k ≤ budgetLog (s^6) (s^11) 1 ε+3 ∧
    let L := gateLog (s^6) (s^11) (s^12) q e k
    L ≤ outputLog (s^6) (s^11) 1 ε (s^12)+4 ∧
    ∃ F : MarkedProvider (s^6) (s^11) g C L r, PacedClusteredAt P s ε F)

theorem build_clocks (gen : FinalTime.Maker.Fermions g C r) (hs : 2 ≤ s)
    (hp : P.side = (s:ℝ)^2) (hi : FinalTime.Instance P (s^6) (s^11) C 1 ε)
    (hc : constant C/(s:ℝ)^6 ≤ ε/4)
    (q : Supply P 1) (e : ∀ i, DyadicSample i ε) : OnlineClocks hi g (allKeys r) q e := by
  constructor
  · have hfee (a : ℕ) : returnBound a (s^6) (s^11) (s^15) P 1 ≤ 2*(a:ℝ)*(s:ℝ)^21 := by
      have hx := tight_bound P a (s^15) hi.electrons hi.cutoff
        ((gap_order hs).2.2.trans_eq (algo hs hp).symm)
      rw [uniform_time hs,Nat.cast_pow,Nat.cast_pow] at hx
      exact hx.trans_eq (by ring)
    obtain ⟨j,hj,hj',hL,hF⟩ := absolute_outputs gen hi
      (K:=s^15) (Nat.succ_le_of_lt (by positivity)) q e
    exact ⟨j,hj,hj',hL,hfee _,hfee _,hF⟩
  obtain ⟨k,hk,hk'⟩ := terminating e hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  obtain ⟨hL,hu⟩ := gateLog_range hi (s^12) q e hk
  obtain ⟨F,hF,_⟩ := clusterGenerator gen hs hp hi.admissible hi.accuracy hi.tol hc q e _ hL
  exact ⟨k,hk,hk',hu,F, paced_clustered_by_le (F:=F) hs hp hi.admissible
    hi.accuracy hi.tol hc hL hF⟩

/-- The two optima are separated and both estimates can be attained,
up to the stated polynomials, with one finite gate per dispatch. -/
theorem onlineComparison (hg : 1 ≤ g) (C : ℕ) :
    ∃ (ε₀ : ℝ) (r : Overhead), 0 < ε₀ ∧ ε₀ < 1/2 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ s₀ : ℕ, 2 ≤ s₀ ∧
      ∀ s : ℕ, s₀ ≤ s →
        ∀ P : Parameters, P.side = (s:ℝ)^2 → P.Admissible (s^6) C →
          (∀ b : Picture, Benchmark r P s g ε b) ∧
          ∃ hi : FinalTime.Instance P (s^6) (s^11) C 1 ε,
            ∀ (q : Supply P 1) (e : ∀ i, DyadicSample i ε), OnlineClocks hi g r q e := by
  obtain ⟨c,ε₀,n₀,hr⟩ := lowerRange_exists g C hg
  obtain ⟨r,⟨gen⟩⟩ := FinalTime.Maker.fermionGenerator hg C
  have ht := overheadFamily gen
  refine ⟨ε₀,allKeys r,hr.2.1,hr.2.2.1,?_⟩
  intro ε he he'
  refine ⟨max (threshold n₀ C ε) (threshold n₀ C (ε/2)),
    (le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro s h P hp ha
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  obtain ⟨hs,_,hc⟩ := large_enough (by positivity : 0 < ε/2) h₂
  have hi : FinalTime.Instance P (s^6) (s^11) C 1 ε :=
    ⟨ha,Nat.succ_le_of_lt (by positivity),Nat.succ_le_of_lt (by positivity),zero_le_one,
      he,he'.trans_lt hr.2.2.1⟩
  exact ⟨benchmark ht.basic.exact_bound hr hg he he' h₁ hp ha,
    hi,build_clocks gen hs hp hi (by linarith)⟩

end CoulombDynamics.Returns
