module

public import CoulombDynamics.Returns.ExampleCost

/-!
# Equal output counts with different asymptotic costs

The exponent in the uniform bound is 21 in s, equivalently 7/2 in n.
The cluster exponent is 18 in s, equivalently 3 in n.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Example

open Execution Model

variable {s g C n₀ : ℕ} {P : Parameters} {ε c ε₀ : ℝ} {r : Overhead}

theorem cluster_cost (hsolve : FinalTime.FermionBound g C r)
    (hr : LowerRange g C c ε₀ n₀) (hg : 1 ≤ g) (hs : 2 ≤ s) (hn : n₀ ≤ s^6)
    (hp : P.side = (s:ℝ)^2) (ha : P.Admissible (s^6) C) (he : 0 < ε)
    (he' : ε ≤ ε₀) (hclose : constant C/(s:ℝ)^6 ≤ ε/2) (b : Picture) :
    let j := clusterLog s ε
    Sandwich P (s^6) (s^11) g b ε (blocks s) (r j+1)
      ((s:ℝ)^18/4) ((2*(overhead r j:ℝ)+1)*(s:ℝ)^18) := by
  intro j
  obtain ⟨l,hl,_,hc,hgates⟩ := cluster_timeline hsolve hs hp ha he
    (he'.trans_lt hr.2.2.1) hclose b
  have h : Achieves P (s^6) (s^11) g b ε (blocks s) (r j+1)
      ((2*(overhead r j:ℝ)+1)*(s:ℝ)^18) := ⟨l,hl,hc,hc.reduced,hgates⟩
  refine ⟨h,h.minimum.1,?_,h.minimum.2⟩
  obtain ⟨w,l',hl',hr',hcost⟩ := h.minimum.1
  have hlow := cluster_floor hr hg hs hn hp ha he he' b _ l' hl' hr'
  rw [hcost] at hlow
  rw [div_le_iff₀ (by norm_num), mul_comm _ (4:ℝ)]
  exact_mod_cast hlow

def Benchmark (r : Overhead) (P : Parameters) (s g : ℕ) (ε : ℝ) (b : Picture) : Prop :=
  let d := detection (s^6) (P.cutoff (s^11))
  let u := algorithm (s^6) (P.cutoff (s^11))
  let j := uniformLog s ε
  let k := clusterLog s ε
  P.cutoff (s^11) = (s:ℝ)^9 ∧ d = 1/(s:ℝ)^16 ∧ u = period s ∧
  (uniform s).length = s^15 ∧ (blocks s).length = s^15 ∧
  (uniform s).sum = 1 ∧ (blocks s).sum = 1 ∧
  (∀ t ∈ uniform s, d ≤ t ∧ t ≤ u) ∧
  (∀ t ∈ blocks s, 0 < t ∧ t ≤ u) ∧
  effective d (uniform s) = (s:ℝ)^15 ∧
  ((s:ℝ)^12 ≤ effective d (blocks s) ∧
    effective d (blocks s) ≤ (s:ℝ)^12 * (1 + 1/(s:ℝ)^14)) ∧
  Sandwich P (s^6) (s^11) g b ε (uniform s) (r j)
    ((s:ℝ)^21/4) (2*(overhead r j:ℝ)*(s:ℝ)^21) ∧
  Sandwich P (s^6) (s^11) g b ε (blocks s) (r k+1)
    ((s:ℝ)^18/4) ((2*(overhead r k:ℝ)+1)*(s:ℝ)^18)

theorem benchmark (hsolve : FinalTime.FermionBound g C r) (hr : LowerRange g C c ε₀ n₀)
    (hg : 1 ≤ g) (he : 0 < ε) (he' : ε ≤ ε₀)
    (hs : threshold n₀ C ε ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (b : Picture) :
    Benchmark r P s g ε b := by
  obtain ⟨hs,hn,hclose⟩ := large_enough he hs
  obtain ⟨hl₁,hl₂,ht₁,ht₂⟩ := schedules hs
  refine ⟨cutoff hs hp,detect hs hp,algo hs hp,hl₁,hl₂,ht₁,ht₂,?_,?_,
    effective_uniform_example hs hp,effective_blocks hs hp,
    uniform_cost hsolve hr hg hs hn hp ha he he' b,
    cluster_cost hsolve hr hg hs hn hp ha he he' hclose b⟩
  · intro t ht
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ht
    rw [detect hs hp,algo hs hp]
    exact (gap_order hs).2
  · intro t ht
    rw [algo hs hp]
    apply cluster_mem (repeatBlock_mem ht) (small_pos hs)
    linarith [(gap_order hs).1,main_gap hs]

end CoulombDynamics.Returns.Example
