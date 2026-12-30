module

public import CoulombDynamics.Endpoints.Maker.Job
public import CoulombDynamics.Uniform.Stream.Stamped

/-!
# Uniform serial circuits with bounded work between successive gates
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform


open FinalTime FinalTime.Maker Fermion Workspace.Borrow

/-- The same finite answers and stopping time can run any of the four
implementations. All polynomial estimates are chosen before the input,
including the estimates for the gate-by-gate controller. -/
theorem FinalTime.online (g C c : ℕ) (hg : 1 ≤ g) :
    ∃ f s a t : Overhead, ∀ {n m : ℕ} {p : Parameters} {T ε : ℝ}
      (hi : FinalTime.Instance p n m C T ε) (q : Supply p T) (e : ∀ k, DyadicSample k ε),
      ∃ k, Stop (fun i => (e i).code) k ∧ k ≤ budgetLog n m T ε+3 ∧
        let L := readIndex n m q e k
        Job (Labelled (g:=g)) hi .full f L ∧
        Job (Labelled (g:=g)) hi .scan s L ∧
        (∀ l, n ≤ c*l → ∀ z : Pairing n l, Job (Paired z (α:=Record m g)) hi .borrowed a L) ∧
        Job (Alternating (ι:=Record m g)) hi .borrowed t L := by
  obtain ⟨⟨f,⟨x⟩⟩,⟨s,⟨y⟩⟩,pairs,⟨t,⟨z⟩⟩⟩ := generators hg C
  obtain ⟨a,⟨u⟩⟩ := pairs c
  refine ⟨f,s,a,t,?_⟩
  intro n m p T ε hi q e
  obtain ⟨k,hk,hk'⟩ := terminating e hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  exact ⟨k,hk,hk',all_job hi q e hk x,all_job hi q e hk y,
    fun l hl v => low_job hi q e hk (u hi q e k hk l hl v),
    low_job hi q e hk (z hi q e k hk)⟩

open Uniform.Clock

/-- A packet is read once per gap. One event emits one finite gate,
including delimiters and all empty visits. Every cut is at the end of
a packet and uses the original data register. -/
theorem Returns.online (g C : ℕ) (hg : 1 ≤ g) :
    ∃ r : Overhead, ∀ {n m K : ℕ} {p : Parameters} {T ε : ℝ},
      ∀ hi : FinalTime.Instance p n m C T ε, 1 ≤ K →
      ∀ (s : Supply p T) (e : ∀ i, DyadicSample i ε),
        let h := halfSample e
        ∃ j, Stop (fun i => (h i).code) j ∧ j ≤ budgetLog n m T (ε/2)+3 ∧
        let L := gateLog n m K s h j
        L ≤ outputLog n m T ε K+5 ∧
        ∃ F : MarkedProvider n m g C L r,
          ∀ gaps : List ℝ, gaps.sum = T → gaps.length = K →
            ∀ pos : ∀ t ∈ gaps, 0 < t, PacedReadout p ε hi.electrons hi.cutoff gaps pos F := by
  obtain ⟨r,⟨gen⟩⟩ := fermionGenerator hg C
  exact ⟨allKeys r,fun hi hK s e => paced_outputs gen hi hK s e⟩

/-- The absolute-time interface reads a pair of signed integers at each
requested time. Differencing needs only the preceding pair. -/
theorem Returns.absolute (g C : ℕ) (hg : 1 ≤ g) :
    ∃ r : Overhead, ∀ {n m K : ℕ} {p : Parameters} {T ε : ℝ},
      ∀ hi : FinalTime.Instance p n m C T ε, 1 ≤ K →
      ∀ (s : Supply p T) (e : ∀ i, DyadicSample i ε),
        let h := halfSample e
        ∃ j, Stop (fun i => (h i).code) j ∧ j ≤ budgetLog n m T (ε/2)+3 ∧
        let L := gateLog n m K s h j
        L ≤ outputLog n m T ε K+5 ∧
        ∃ F : MarkedProvider n m g C L r, AbsoluteReadout hi K s F := by
  obtain ⟨r,⟨gen⟩⟩ := fermionGenerator hg C
  exact ⟨allKeys r,fun hi hK s e => absolute_outputs gen hi hK s e⟩

end CoulombDynamics
