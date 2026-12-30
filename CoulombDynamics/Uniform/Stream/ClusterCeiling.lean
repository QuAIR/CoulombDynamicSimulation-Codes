module

public import CoulombDynamics.Uniform.Stream.ClusterGenerated

/-!
# Clock clusters generated at any sufficient numerical precision
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Returns.Example
open Workspace.Free (axisCost axisCost_le)
open FinalTime (operationBits)
variable {s C g L : ℕ} {P : Parameters} {ε : ℝ} {r : Overhead}

def SeparatedAt (P : Parameters) (s g : ℕ) (b : Picture) (ε : ℝ) (r : Overhead) (j : ℕ) : Prop :=
  let a := operationBits (periodBudget r) j + 1
  let G := returnBound (periodBudget r j) (s^6) (s^11) (s^12) P 1
  G ≤ 2*(periodBudget r j:ℝ)*(s:ℝ)^18 ∧
  ∃ l : Run (s^6) (s^11) g (r j+1),
    RunSpec P b ε (blocks s) G l ∧
    Traffic P (s^12) 1 (periodBudget r) (periodCharge r) j l ∧
    ∃ k : Run (s^6) (s^11) g (r j+1),
      Rendering P (s^12) 1 (periodBudget r) (periodCharge r) j a (charge r j) l k ∧
      Encoded a (charge r j) k ∧ Edits (Frame.unitError a) l k ∧
      (∀ z ∈ k, 1 ≤ z.gates.length) ∧ RunSpec P b ε (blocks s) G k ∧
      ∀ u, Edits (Frame.unitError a) k u →
        (∀ z ∈ u, 1 ≤ z.gates.length) ∧ RunSpec P b ε (blocks s) G u

def ClusteredAt (P : Parameters) (s : ℕ) (ε : ℝ)
    (F : MarkedProvider (s^6) (s^11) g C L r) : Prop :=
  let d := Nat.clog 2 (s^12)
  ∃ (hm : 1 ≤ s^11) (room : 4*axisCost (s^11) + (4*L+25) ≤ charge r L)
    (size : d ≤ L) (hh : 0 ≤ period s) (ht : period s ≤ (2:ℝ)^L),
  ∀ sup : ∀ t : ℝ, Supply P t, ∀ mode : Picture,
    let f := ((sup 1).sample (L+7)).prefactor
    let B : Board (s^6) (s^11) g C L d r := ⟨hm,room,size,mode,f.code,F⟩
    Cluster.Produced P (period s) (smallGap s) (s^12) (count s) ε B (answer C d sup hh ht)

theorem clustered_by_le (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε < 1/2)
    (hclose : constant C/(s:ℝ)^6 ≤ ε/4)
    {F : MarkedProvider (s^6) (s^11) g C L r}
    (hL₀ : clusterLog s ε ≤ L)
    (hF : Valid P 1 (ε/2/(↑(s^12:ℕ):ℝ)/3) F.base) : ClusteredAt P s ε F := by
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
  refine ⟨hm,hc,hsize,hh.le,ht,?_⟩
  intro sup mode
  let f := ((sup 1).sample (L+7)).prefactor
  let B : Board (s^6) (s^11) g C L d r := ⟨hm,hc,hsize,mode,f.code,F⟩
  exact (Cluster.batch_le hn ha he he' hk hh (period_time hs) (small_pos hs).le hR
    ((span_error g hs hp ha).trans hclose) hL₀ B hF sup rfl ht).generated hi hL hk hK

theorem ClusteredAt.separated
    {F : MarkedProvider (s^6) (s^11) g C L r}
    (h : ClusteredAt P s ε F) (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (mode : Picture) : SeparatedAt P s g mode ε r L := by
  obtain ⟨hm,_,_,_,_,hr⟩ := h
  obtain ⟨_,l,_,_,hl,htr,u,_,_,hu⟩ := hr (witness P) mode
  refine ⟨?_,l,hl,htr,u,hu⟩
  have hn : 1 ≤ s^6 := Nat.succ_le_of_lt (by positivity)
  have hx := tight_bound P (periodBudget r L) (s^12) hn hm (algo hs hp).symm.le
  rw [period_time hs,Nat.cast_pow,Nat.cast_pow] at hx
  exact hx.trans_eq (by ring)

theorem separated_by_le (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε < 1/2)
    (hclose : constant C/(s:ℝ)^6 ≤ ε/4)
    {F : MarkedProvider (s^6) (s^11) g C L r}
    (hL₀ : clusterLog s ε ≤ L)
    (hF : Valid P 1 (ε/2/(↑(s^12:ℕ):ℝ)/3) F.base)
    (mode : Picture) : SeparatedAt P s g mode ε r L :=
  (clustered_by_le (F:=F) hs hp ha he he' hclose hL₀ hF).separated hs hp mode

end CoulombDynamics.Uniform.Clock
