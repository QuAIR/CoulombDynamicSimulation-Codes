module

public import CoulombDynamics.Endpoints.SharedBoard
public import CoulombDynamics.Endpoints.SharedFinal

/-!
# Common physical input readings for final time and all prescribed cuts
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Uniform.Clock

open FinalTime.Maker

/-- The first scan and the integer fields suffice for the common
construction. This includes the case of arbitrarily large side length. -/
theorem Uniform.Reading.observe {n m C : ℕ} {p : Parameters} {T ε : ℝ}
    (hi : FinalTime.Instance p n m C T ε) (K : ℕ)
    (s : Supply p T) (e : ∀ i, DyadicSample i ε) :
    ∃ j, Stop (fun i => (e i).code) j ∧ j ≤ budgetLog n m T ε+3 ∧
      Startup.Produces n m K s e j ∧
      let L := readIndex n m s e j
      let x := Reading.capture s (Reading.digits C L)
      Reading.Bounded n C L (Reading.digits C L) x ∧
      x.Matches n m C L p T ε ∧ x.Possible n m C L := by
  obtain ⟨j,hj,hj',hb,hm⟩ := Reading.available hi s e
  exact ⟨j,hj,hj',Startup.configureCuts hi s e hj K,hb,hm,p,T,ε,hm⟩

namespace Returns

/-- One provider selected using the integer fields, prior to the
schedule, timestamps, choice of picture and compatible physical instance.
The readout theorem includes the cut locations for the very same word. -/
theorem shared (g C : ℕ) (hg : 1 ≤ g) :
    ∃ r : Overhead, ∀ {n m K L : ℕ} (x : Reading) (hx : x.Possible n m C L), 1 ≤ K →
      (∀ k, Reading.Reader.Answers x C L (Reading.digits C L) k) ∧
      let b := Reading.digits C L
      let s := witness (x.model b) (x.horizon b)
      let e := halfSample (halfSample (fun i => DyadicSample.ofFloor i (Reading.tolerance L)))
      ∃ j, Stop (fun i => (e i).code) j ∧ j ≤ 2*L+10 ∧
        Startup.Produces n m K s e j ∧
        let J := gateLog n m K s e j
        J ≤ 2*L + Nat.clog 2 K + 13 ∧
        ∃ F : MarkedProvider n m g (2*C) J r, CommonReadout hx K F := by
  obtain ⟨r,⟨gen⟩⟩ := fermionGenerator hg (2*C)
  refine ⟨allKeys r,?_⟩
  intro n m K L x hx hk
  refine ⟨Reading.Reader.all_queries hx,?_⟩
  intro b s e
  obtain ⟨hi',_,h₁⟩ := Preparation.half_bounds hx.instance_horizon
  obtain ⟨hi'',_,h₂⟩ := Preparation.half_bounds hi'
  obtain ⟨j,k,hj,hj',_,hd,hJ,hu,hF,_⟩ := calibrated gen hi'' hk s e
  have hlog := hx.logs.2
  have hl : budgetLog n m (x.horizon (Reading.digits C L))
      (Reading.tolerance L/2/2) ≤ 2*L+7 := by omega
  refine ⟨j,hj,hj'.trans (by omega),Startup.configureCuts hi'' s e hj K,hu.trans ?_,
    readProvider gen hi'' hk hJ s e hd,common_readout hx hk hJ hF⟩
  unfold outputLog
  omega

end Returns

end CoulombDynamics
