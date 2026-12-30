module

public import CoulombDynamics.Uniform.Startup.Boot
public import CoulombDynamics.Endpoints.Maker.Provider

/-!
# Two stopping loops for the precision of a return schedule
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Startup

open Execution Model Machine CoulombDynamics.Frame

open FinalTime Returns

variable {n m C b : ℕ} {p : Parameters} {T ε : ℝ}

theorem configuredAt (hi : Instance p n m C T ε) (a : Supply p T)
    (s : ∀ i, DyadicSample i ε) (hs : Stop (fun k => (s k).code) b) (K : ℕ)
    {w : ℕ} (hcap : outputLog n m T ε K + 4 ≤ w) :
    let R := readRatio n m w a s b
    b ≤ w ∧ Scan.Into w (fun k => (s k).code) b ∧
      ∃ d ≤ w, ∃ k ≤ w, Doubling.Ends R w d ∧ Doubling.Ends K w k ∧
        max 4 (Doubling.run R w d .index) + Doubling.run K w k .index + 3 =
          Clock.gateLog n m K a s b ∧
        work b d k ≤ rate * (3*(w+1)) ∧ bits w ≤ rate * (w+1) := by
  intro R
  have hw : budgetLog n m T ε + 4 ≤ w := by unfold outputLog at hcap; omega
  obtain ⟨hb,hf,d,hd,hd',hu,_⟩ := configure hi a s hs hw
  have hK : K ≤ 2^w := (Nat.le_pow_clog (by decide : 1 < 2) K).trans
    (Nat.pow_le_pow_right (by decide) (by unfold outputLog at hcap; omega))
  obtain ⟨k,hk,hk',hv⟩ := Doubling.first hK
  refine ⟨hb,hf,d,hd,k,hk,hd',hk',?_,cost_bound hb hd hk⟩
  unfold R
  rw [hu,hv]
  rfl

end CoulombDynamics.Uniform.Startup
