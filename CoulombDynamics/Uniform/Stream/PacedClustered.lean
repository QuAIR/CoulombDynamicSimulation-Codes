module

public import CoulombDynamics.Uniform.Stream.PacedClusterProof

/-!
# Clustered cadence with an output at every visit

The active train has s^12 periods. Its s^15 cut positions are distinct
before and after all allowed local perturbations. Both the physical
length and the clock and rotation charges use the active period count.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Returns.Example
open Workspace.Free (axisCost axisCost_le)
open FinalTime (operationBits)
open Rotation Rotation.Interpreter

namespace Cluster

variable {n m g C L d k R : ℕ} {r : Overhead}
    {P : Parameters} {h a ε : ℝ} {B : Board n m g C L d r}
    {q : Packet C L d} {hn : 1 ≤ n}

theorem counter_capacity (hk : k ≤ 2^L) (hn' : n ≤ 2^L) (hR : R+1 ≤ n)
    (i : ℕ) (hi : i ≤ k*(R+1)) : i+R < 2^(2*L+1) := by
  have hs : R+1 ≤ 2^L := hR.trans hn'
  have hu := hi.trans (Nat.mul_le_mul hk hs)
  have hl : 2^L ≤ 2^L*2^L := Nat.le_mul_of_pos_right _ (by positivity)
  rw [two_mul,pow_succ,pow_add]
  omega

/-- The arithmetic evaluator sees exactly these bounded operands at
every active visit and also for every inserted marker gate. -/
theorem equipment (B : Board n m g C L d r) (hn : 1 ≤ n) (R : ℕ)
    (p : List (Packet C L d)) :
    let f := Interpreter.precision (pacedBudget r)
    ∀ x ∈ B.pacedSymbols hn R p, ∀ s, x = some s →
      Bank.Fits f (charge r) L (bits (f L+1)) s.2.mass ∧
      Bank.Fits f (charge r) L (f L+4) (angleScript (f L) s.2.angle s.2.piScale) ∧
      Bank.bill (f L) s ≤ Bank.work f (charge r) L :=
  by
    intro f x hx s he
    exact Bank.equipment (B.paced_admitted hn R p x hx s he) f

end Cluster

variable {s C g L : ℕ} {P : Parameters} {ε : ℝ} {r : Overhead}

def PacedClusteredAt (P : Parameters) (s : ℕ) (ε : ℝ)
    (F : MarkedProvider (s^6) (s^11) g C L r) : Prop :=
  let d := Nat.clog 2 (s^12)
  let v := Cluster.pacedBudget r
  s^12 * (count s + 1) = s^15 ∧
  s^15 + count s < 2^(2*L+1) ∧
  returnBound (v L) (s^6) (s^11) (s^12) P 1 ≤ 2*(v L:ℝ)*(s:ℝ)^18 ∧
  returnBound (tariff r v L) (s^6) (s^11) (s^12) P 1 ≤ 2*(tariff r v L:ℝ)*(s:ℝ)^18 ∧
  ∃ (hn : 1 ≤ s^6) (hm : 1 ≤ s^11)
    (room : 4*axisCost (s^11) + (4*L+25) ≤ charge r L)
    (size : d ≤ L) (hh : 0 ≤ period s) (ht : period s ≤ (2:ℝ)^L),
  ∀ sup : ∀ t : ℝ, Supply P t, ∀ mode : Picture,
    let f := ((sup 1).sample (L+7)).prefactor
    let B : Board (s^6) (s^11) g C L d r := ⟨hm,room,size,mode,f.code,F⟩
    Cluster.Periodic P (period s) (smallGap s) (s^12) (count s) ε B hn (answer C d sup hh ht)

theorem paced_clustered_by_le (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε < 1/2)
    (hclose : constant C/(s:ℝ)^6 ≤ ε/4)
    {F : MarkedProvider (s^6) (s^11) g C L r}
    (hL₀ : clusterLog s ε ≤ L)
    (hF : Valid P 1 (ε/2/(↑(s^12:ℕ):ℝ)/3) F.base) : PacedClusteredAt P s ε F := by
  have hn : 1 ≤ s^6 := Nat.succ_le_of_lt (by positivity)
  have hm : 1 ≤ s^11 := Nat.succ_le_of_lt (by positivity)
  have hk : 1 ≤ s^12 := Nat.succ_le_of_lt (by positivity)
  let d := Nat.clog 2 (s^12)
  have hi : FinalTime.Instance P (s^6) (s^11) C 1 ε := ⟨ha,hn,hm,by norm_num,he,he'⟩
  have hL : budgetLog (s^6) (s^11) 1 ε ≤ L :=
    (log_mono _ _ zero_le_one le_rfl (by positivity : 0 < ε/2) (by linarith : ε/2 ≤ ε)).trans
      (by unfold clusterLog outputLog at hL₀; omega)
  have hsize : d ≤ L := by unfold d; unfold clusterLog outputLog at hL₀; omega
  have hK : s^12 ≤ 2^L := (Nat.le_pow_clog (b:=2) (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) hsize)
  have hR : count s+1 ≤ s^6 := by
    rw [count_add_one hs]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hh : 0 < period s := by unfold period; positivity
  have ht : period s ≤ (2:ℝ)^L := by
    refine le_trans ?_ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    rw [← period_time hs]
    exact le_mul_of_one_le_left hh.le (by exact_mod_cast hk)
  have hc : 4*axisCost (s^11)+(4*L+25) ≤ charge r L := by
    have := axisCost_le hn hm zero_le_one he (by linarith) hL
    rw [charge_eq,overhead_apply]
    omega
  have hnumber : s^12 * (count s + 1) = s^15 := by
    rw [count_add_one hs,← pow_add]
  have hstorage : s^15 + count s < 2^(2*L+1) := by
    have hn' : s^6 ≤ 2^L := by
      exact_mod_cast hi.scale.1.trans (pow_le_pow_right₀ (by norm_num) hL)
    rw [← hnumber]
    exact Cluster.counter_capacity hK hn' hR _ le_rfl
  have hcost (B : ℕ) :
      returnBound B (s^6) (s^11) (s^12) P 1 ≤ 2*(B:ℝ)*(s:ℝ)^18 := by
    have hh' := tight_bound P B (s^12) hn hm (algo hs hp).symm.le
    rw [period_time hs,Nat.cast_pow,Nat.cast_pow] at hh'
    exact hh'.trans_eq (by ring)
  refine ⟨hnumber,hstorage,hcost _,hcost _,hn,hm,hc,hsize,hh.le,ht,?_⟩
  intro sup mode
  let f := ((sup 1).sample (L+7)).prefactor
  let B : Board (s^6) (s^11) g C L d r := ⟨hm,hc,hsize,mode,f.code,F⟩
  exact (Cluster.paced_batch_le hn ha he he' hk hh (period_time hs) (small_pos hs).le hR
    ((span_error g hs hp ha).trans hclose) hL₀ B hF sup rfl ht).generate hi hL hK hR (period_time hs)

end CoulombDynamics.Uniform.Clock
