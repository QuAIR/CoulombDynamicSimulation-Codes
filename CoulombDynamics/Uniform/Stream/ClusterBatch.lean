module

public import CoulombDynamics.Uniform.Stream.ClusterAligned
public import CoulombDynamics.Uniform.Stream.ClockCeiling
public import CoulombDynamics.Uniform.Stream.ClusterActive

/-!
# One packet and one lab provider for a whole period train
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Cluster

open Execution Model Returns Returns.Streaming FinalTime.Builder
open Rotation
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)

variable {n m g C L k R d : ℕ} {r : Overhead}
  {P : Parameters} {ε h a : ℝ} {b : Picture} {s : ∀ t : ℝ, Supply P t}

def Batch (P : Parameters) (h a : ℝ) (k R : ℕ) (ε : ℝ)
    (B : Board n m g C L d r) (q : Packet C L d) : Prop :=
  let G := returnBound (overhead r L + 1) n m k P 1
  let input := List.replicate k q
  let t := B.extended R input
  B.Priced P (List.replicate k h) input ∧
  ∃ l : Run n m g (r L+1), t.map (Option.map interpret) = marked l ∧
    B.Aligned q k R l ∧
    RunSpec P B.mode (3*ε/4) (repeatBlock (cluster h a R) k) G l ∧
    (∀ i ∈ l, 1 ≤ i.gates.length ∧ Program.Printable (charge r L) i.gates) ∧
    Emit n k G (charge r L+10) l

theorem repeated_request (B : Board n m g C L d r) (s : ∀ t : ℝ, Supply P t) (k : ℕ)
    (pos : ∀ t ∈ List.replicate k h, 0 < t) (hh : 0 ≤ h) (hu : h ≤ (2:ℝ)^L) :
    (List.replicate k (answer C d s hh hu)).map B.requestOf =
      requests (consult B.provider.base s) (schedule L d (List.replicate k h) pos s) := by
  rw [requests_schedule,List.map_replicate,List.map_replicate,ask_eq _ _ _ hh hu,
    Board.requestOf,answer_eq]

theorem batch_le (hn : 1 ≤ n) (ha : P.Admissible n C) (he : 0 < ε) (he' : ε < 1/2)
    (hk : 1 ≤ k) (hh : 0 < h) (ht : (k:ℝ)*h = 1) (ha' : 0 ≤ a) (hR : R+1 ≤ n)
    (hclose : (R:ℝ)*a*Returns.speed P n m g ≤ ε/4)
    (hL : outputLog n m 1 (ε/2) k ≤ L)
    (B : Board n m g C L (Nat.clog 2 k) r)
    (hF : Valid P 1 (ε/2/k/3) B.provider.base)
    (s : ∀ t : ℝ, Supply P t)
    (hf : B.code = ((s 1).sample (L+7)).prefactor.code)
    (hu : h ≤ (2:ℝ)^L) : Batch P h a k R ε B (answer C _ s hh.le hu) := by
  let gaps := List.replicate k h
  have pos : ∀ t ∈ gaps, 0 < t := fun t ht => (List.mem_replicate.mp ht).2.symm ▸ hh
  have hsize : gaps.length = k := List.length_replicate
  have hsum : gaps.sum = 1 := by
    rw [show gaps = List.replicate k h from rfl,List.sum_replicate,nsmul_eq_mul,ht]
  have hj : outputLog n m gaps.sum (ε/2) gaps.length ≤ L := by rw [hsize,hsum]; exact hL
  have hv : Valid P gaps.sum (ε/2/gaps.length/3) B.provider.base := by
    rw [hsum,hsize]
    exact hF
  let d := Nat.clog 2 k
  let input := List.replicate k (answer C d s hh.le hu)
  let items := schedule L d gaps pos s
  have h₁ : input.map B.requestOf = requests (consult B.provider.base s) items :=
    repeated_request B s k pos hh.le hu
  obtain ⟨l,hl,hr,hs,_⟩ := streamed_by_le hn B.hm ha he he' gaps pos (by omega) hj hv s B.mode
  have hc : Executed (r:=r) B.reference (consult B.provider.base s) P B.mode ε items l := by
    unfold Board.reference
    rw [hf]
    change Executed (r:=r)
      (driver n g B.hm L (Nat.clog 2 gaps.length) r ((s gaps.sum).sample (L+7)).prefactor.code B.mode)
      (consult B.provider.base s) P B.mode ε (schedule L (Nat.clog 2 gaps.length) gaps pos s) l at hl
    rw [hsize,hsum] at hl
    exact hl
  have hg : items.map Item.delay = gaps := schedule_delays _ _ _ _ _
  have hg' : items.length = k := by
    have := congrArg List.length hg
    rw [List.length_map,hsize] at this
    exact this
  have herr : (k:ℝ)*(ε/2/items.length) + R*a*Returns.speed P n m g ≤ 3*ε/4 := by
    rw [hg',mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
    linarith
  have hready : B.reference.Ready 0 (input.map B.requestOf) (memory r L) :=
    h₁.symm ▸ hc.pass.ready
  have hdecode : (B.symbols input).map (Option.map interpret) = marked l := by
    rw [B.symbols_eq ((s 1).sample (L+7)).prefactor hf hready,h₁,hc.pass.markers]
  have hx := active hc.pass hs.1 hr.1 hh ha' (by positivity) hR herr
  rw [ht] at hx
  exact ⟨B.priced hn gaps ((s 1).sample (L+7)).prefactor hf h₁ hg hc.pass,
    expand a R l,B.extended_eq a R hdecode,
    B.aligned a R (B.prefixes ((s 1).sample (L+7)).prefactor hf h₁ hc.pass),hx⟩

theorem batch (hn : 1 ≤ n) (ha : P.Admissible n C) (he : 0 < ε) (he' : ε < 1/2)
    (hk : 1 ≤ k) (hh : 0 < h) (ht : (k:ℝ)*h = 1) (ha' : 0 ≤ a) (hR : R+1 ≤ n)
    (hclose : (R:ℝ)*a*Returns.speed P n m g ≤ ε/4)
    (hL : L = outputLog n m 1 (ε/2) k)
    (B : Board n m g C L (Nat.clog 2 k) r)
    (hF : Valid P 1 (ε/2/k/3) B.provider.base)
    (s : ∀ t : ℝ, Supply P t)
    (hf : B.code = ((s 1).sample (L+7)).prefactor.code)
    (hu : h ≤ (2:ℝ)^L) : Batch P h a k R ε B (answer C _ s hh.le hu) :=
  batch_le hn ha he he' hk hh ht ha' hR hclose hL.ge B hF s hf hu

end CoulombDynamics.Uniform.Clock.Cluster
