module

public import CoulombDynamics.Uniform.Stream.ClusterService

/-!
# All physical cuts of the serviced periodic train
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Cluster

open Execution Model Returns Returns.Streaming Rotation

open Preparation
open FinalTime (operationError)
open Returns.Example

variable {n m g C L d k R : ℕ} {r : Overhead} {P : Parameters}
    {ε h a : ℝ} {B : Board n m g C L d r} {hn : 1 ≤ n} {q : Packet C L d}

/-- Charge preparation and restoration once per execution, including
when the number of requested cuts greatly exceeds the period count.
The same program has distinct physical positions at all requested cuts. -/
def Serviced (P : Parameters) (h a : ℝ) (k R : ℕ) (ε : ℝ)
    (B : Board n m g C L d r) (hn : 1 ≤ n) (q : Packet C L d) : Prop :=
  let v := Preparation.reserve C (pacedBudget r)
  let G := returnBound (v L) n m k P 1
  let gaps := repeatBlock (cluster h a R) k
  let input := List.replicate k q
  let t := B.pacedSymbols hn R input
  let c := B.bill (pacedBudget r) input t
  Periodic P h a k R (ε/2) B hn q ∧
  (slots C n:ℝ) + c + slots C n ≤ returnBound (Preparation.reserve C (tariff r (pacedBudget r)) L) n m k P 1 ∧
  ∃ l : Run n m g (r L+1),
    PrefixReader B hn q k R l ∧
    l.word.length = slots C n + ((B.log 0 input).length + k*(R+1)) + slots C n ∧
    Distinct k R l ∧ RunSpec P B.mode ε gaps G l ∧
    ∀ j, Edits (operationError v L) l j → Distinct k R j ∧ RunSpec P B.mode ε gaps G j

theorem Periodic.serviced (h₀ : Periodic P h a k R (ε/2) B hn q)
    (hi : FinalTime.Instance P n m C 1 ε) (hL : budgetLog n m 1 ε ≤ L)
    (hk : 1 ≤ k) (hK : k ≤ 2^L) : Serviced P h a k R ε B hn q := by
  have h₁ := h₀
  obtain ⟨_,hb,_,u,_,_,hx,_,_,hu,hd,hr,_⟩ := h₁
  have hsize : 1 ≤ (repeatBlock (cluster h a R) k).length := by
    rw [repeatBlock_length,cluster_length]
    exact hk.trans (Nat.le_mul_of_pos_right _ (by omega))
  let p := passGate B hn
  have he : Program.eval p = 1 := blank_eval _ _ _
  have hp : p.length = slots C n := by
    rw [show p = passGate B hn from rfl,passGate,run_length,blank,List.length_replicate]
  obtain ⟨ho,ho'⟩ := passes_spec hi hL hk hK hsize he hp hr
  have hu' : u ≠ [] := by
    intro h
    rw [← hr.1,h,Timeline.gaps_nil,List.length_nil] at hsize
    omega
  have hs := passes_nonempty p hd.nonempty
  refine ⟨h₀,?_,passes p u,readCut_eq hd.length hx,?_,distinct_of_gaps ho.1 hs,ho,?_⟩
  · exact (add_le_add_left (add_le_add_right hb _) _).trans
      (returns_bound C n (tariff r (pacedBudget r)) hk zero_le_one)
  · rw [passes_word _ _ hu',List.length_append,List.length_append,hp,hu]
  intro j hj
  exact ⟨distinct_of_gaps (ho' _ hj).1 (nonempty_edits hj hs),ho' _ hj⟩

end CoulombDynamics.Uniform.Clock.Cluster
