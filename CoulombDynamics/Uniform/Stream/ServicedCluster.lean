module

public import CoulombDynamics.Uniform.Stream.ClusterPass

/-!
# Accounting by active periods with a distinct output at each cut
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Returns.Example

open Workspace.Free (axisCost)

variable {s g C L : ℕ} {P : Parameters} {ε : ℝ} {r : Overhead}

def ReadyCluster (P : Parameters) (s : ℕ) (ε : ℝ)
    (F : MarkedProvider (s^6) (s^11) g C L r) : Prop :=
  let d := Nat.clog 2 (s^12)
  let v := Cluster.pacedBudget r
  s^12 * (count s + 1) = s^15 ∧
  s^15 + count s < 2^(2*L+1) ∧
  returnBound (Preparation.reserve C v L) (s^6) (s^11) (s^12) P 1 ≤ 2*(Preparation.reserve C v L:ℝ)*(s:ℝ)^18 ∧
  returnBound (Preparation.reserve C (tariff r v) L) (s^6) (s^11) (s^12) P 1 ≤ 2*(Preparation.reserve C (tariff r v) L:ℝ)*(s:ℝ)^18 ∧
  ∃ (hn : 1 ≤ s^6) (hm : 1 ≤ s^11)
    (room : 4*axisCost (s^11) + (4*L+25) ≤ charge r L)
    (size : d ≤ L) (hh : 0 ≤ period s) (ht : period s ≤ (2:ℝ)^L),
  ∀ sup : ∀ t : ℝ, Supply P t, ∀ mode : Picture,
    let f := ((sup 1).sample (L+7)).prefactor
    let B : Board (s^6) (s^11) g C L d r := ⟨hm,room,size,mode,f.code,F⟩
    Cluster.Serviced P (period s) (smallGap s) (s^12) (count s) ε B hn (answer C d sup hh ht)

theorem PacedClusteredAt.prepare {F : MarkedProvider (s^6) (s^11) g C L r}
    (h : PacedClusteredAt P s (ε/2) F)
    (hi : FinalTime.Instance P (s^6) (s^11) C 1 ε) (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (hj : budgetLog (s^6) (s^11) 1 ε ≤ L) : ReadyCluster P s ε F := by
  obtain ⟨hn₁,hs₁,_,_,hn,hm,room,size,hh,ht,w⟩ := h
  have hcost (a : ℕ) : returnBound a (s^6) (s^11) (s^12) P 1 ≤ 2*(a:ℝ)*(s:ℝ)^18 := by
    have hb := tight_bound P a (s^12) hn hm (algo hs hp).symm.le
    rw [period_time hs,Nat.cast_pow,Nat.cast_pow] at hb
    exact hb.trans_eq (by ring)
  refine ⟨hn₁,hs₁,hcost _,hcost _,hn,hm,room,size,hh,ht,?_⟩
  intro sup mode
  exact (w sup mode).serviced hi hj (by exact Nat.succ_le_of_lt (by positivity))
    ((Nat.le_pow_clog (b:=2) (by decide) _).trans (Nat.pow_le_pow_right (by decide) size))

end CoulombDynamics.Uniform.Clock
