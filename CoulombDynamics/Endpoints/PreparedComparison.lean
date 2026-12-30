module

public import CoulombDynamics.Endpoints.OnlineComparison
public import CoulombDynamics.Endpoints.PreparedReturns
public import CoulombDynamics.Uniform.Stream.ServicedCluster

/-!
# Uniform and clustered schedules including input directory costs
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

open Example CoulombDynamics.Uniform Uniform.Clock
open CoulombDynamics.Frame (DyadicSample)

variable {s g C : ℕ} {P : Parameters} {ε : ℝ} {r : Overhead}

/-- The two controllers receive the same oracle answers. Each pays for
its two boundary scans once. The clustered cost uses the number of
periods, and all requested cut positions remain distinct. -/
def PreparedClocks (hi : FinalTime.Instance P (s^6) (s^11) C 1 ε)
    (g : ℕ) (r : Overhead) (q : Supply P 1) (e : ∀ i, DyadicSample i ε) : Prop :=
  let z := halfSample e
  let f := Preparation.reserve C (portFee r)
  let t := Preparation.reserve C (stampedFee r)
  (∃ j, Stop (fun i => (halfSample z i).code) j ∧ j ≤ budgetLog (s^6) (s^11) 1 ε+5 ∧
    Startup.Produces (s^6) (s^11) (s^15) q (halfSample z) j ∧
    let L := gateLog (s^6) (s^11) (s^15) q (halfSample z) j
    L ≤ uniformLog s ε+6 ∧
    returnBound (f L) (s^6) (s^11) (s^15) P 1 ≤ 2*(f L:ℝ)*(s:ℝ)^21 ∧
    returnBound (t L) (s^6) (s^11) (s^15) P 1 ≤ 2*(t L:ℝ)*(s:ℝ)^21 ∧
    ∃ F : MarkedProvider (s^6) (s^11) g C L r, PreparedReadout hi (s^15) q F) ∧
  (∃ k, Stop (fun i => (z i).code) k ∧ k ≤ budgetLog (s^6) (s^11) 1 ε+4 ∧
    Startup.Produces (s^6) (s^11) (s^12) q z k ∧
    let L := gateLog (s^6) (s^11) (s^12) q z k
    L ≤ outputLog (s^6) (s^11) 1 ε (s^12)+5 ∧
    ∃ F : MarkedProvider (s^6) (s^11) g C L r, ReadyCluster P s ε F)

theorem OnlineClocks.prepare {hi' : FinalTime.Instance P (s^6) (s^11) C 1 (ε/2)}
    {q : Supply P 1} {e : ∀ i, DyadicSample i ε}
    (h : OnlineClocks hi' g r q (halfSample e))
    (hi : FinalTime.Instance P (s^6) (s^11) C 1 ε) (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2) :
    PreparedClocks hi g r q e := by
  obtain ⟨⟨j,hj,hj',hL,_,_,F,hF⟩,⟨k,hk,hk',hJ,G,hG⟩⟩ := h
  obtain ⟨_,ha,hb⟩ := Preparation.half_bounds hi
  obtain ⟨hi'',hc,hd⟩ := Preparation.half_bounds hi'
  constructor
  · have hfee (a : ℕ) : returnBound a (s^6) (s^11) (s^15) P 1 ≤ 2*(a:ℝ)*(s:ℝ)^21 := by
      have hx := tight_bound P a (s^15) hi.electrons hi.cutoff
        ((gap_order hs).2.2.trans_eq (algo hs hp).symm)
      rw [uniform_time hs,Nat.cast_pow,Nat.cast_pow] at hx
      exact hx.trans_eq (by ring)
    have he : uniformLog s (ε/2) ≤ uniformLog s ε+1 :=
      outputLog_half (s^6) (s^11) (s^15) 1 ε
    refine ⟨j,hj,by omega,Startup.configureCuts hi'' q (halfSample (halfSample e)) hj (s^15),
      by omega,hfee _,hfee _,F,
      with_passes hF (Nat.succ_le_of_lt (by positivity)) ?_⟩
    have h₁ := (readIndex_spec (s^6) (s^11) hi''.time hi''.accuracy q
      (halfSample (halfSample e)) hj).1
    unfold gateLog
    omega
  have he := outputLog_half (s^6) (s^11) (s^12) 1 ε
  refine ⟨k,hk,by omega,Startup.configureCuts hi' q (halfSample e) hk (s^12),
    by omega,G,hG.prepare hi hs hp ?_⟩
  have h₂ := (readIndex_spec (s^6) (s^11) hi'.time hi'.accuracy q (halfSample e) hk).1
  unfold gateLog
  omega

/-- The two optima are separated and both estimates can be attained,
up to the stated polynomials, including the two boundary passes. -/
theorem preparedComparison (hg : 1 ≤ g) (C : ℕ) :
    ∃ (ε₀ : ℝ) (r : Overhead), 0 < ε₀ ∧ ε₀ < 1/2 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ s₀ : ℕ, 2 ≤ s₀ ∧
      ∀ s : ℕ, s₀ ≤ s →
        ∀ P : Parameters, P.side = (s:ℝ)^2 → P.Admissible (s^6) C →
          (∀ b : Picture, Benchmark r P s g ε b) ∧
          ∃ hi : FinalTime.Instance P (s^6) (s^11) C 1 ε,
            ∀ (q : Supply P 1) (e : ∀ i, DyadicSample i ε), PreparedClocks hi g r q e := by
  obtain ⟨ε₀,r,h₀,h₁,h⟩ := onlineComparison hg C
  refine ⟨ε₀,r,h₀,h₁,?_⟩
  intro ε he hu
  obtain ⟨a,ha,f⟩ := h ε he hu
  obtain ⟨b,_,t⟩ := h (ε/2) (by positivity) (by linarith)
  refine ⟨max a b,ha.trans (le_max_left _ _),?_⟩
  intro s hs P hp hm
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs
  obtain ⟨hb,hi,_⟩ := f s hs₁ P hp hm
  obtain ⟨_,hi',h'⟩ := t s hs₂ P hp hm
  exact ⟨hb,hi,fun q e => (h' q (halfSample e)).prepare hi (ha.trans hs₁) hp⟩

end CoulombDynamics.Returns
