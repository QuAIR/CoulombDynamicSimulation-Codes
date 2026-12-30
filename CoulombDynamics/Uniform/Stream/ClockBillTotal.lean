module

public import CoulombDynamics.Uniform.Stream.ClockBill

/-!
# Arithmetic work of both finite return-time generators

The control charge includes idle visits. The integer rendering charge
uses the exact postorder scripts fetched by the source port.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Returns.Example
open Rotation Stream.Cursor

variable {n m g C L k R d : ℕ} {r : Overhead} {P : Parameters} {ε h a : ℝ}
  {B : Board n m g C L d r} {q : Packet C L d} {p : List (Packet C L d)}
  {l u : Run n m g (r L)} {gaps : List ℝ}

def Board.bill {W : Type} (B : Board n m g C L d r) (s : Overhead)
    (p : List (Packet C L d)) (t : List (Option (Source W))) :=
  cost (B.log 0 p) + p.length*(time+portTime) + tapes (FinalTime.operationBits s L + 1) t

theorem Board.Agreement.total (x : B.Agreement P ε gaps p l u) (hn : 1 ≤ n) (ht : 0 ≤ gaps.sum) :
    (B.bill (overhead r) p (B.symbols p):ℝ) ≤
      returnBound (tariff r (overhead r) L) n m gaps.length P gaps.sum := by
  obtain ⟨⟨hd,_,ha,hr,_⟩,hp,_⟩ := x
  have hc : l.length ≤ gaps.length*n := by
    rw [← Timeline.length_gaps,hr.1]
    exact Nat.le_mul_of_pos_right _ hn
  exact combined (s:=overhead r) ht hd ha hr.2.1 hc hp.2.2

theorem Cluster.Produced.total (x : Cluster.Produced P h a k R ε B q)
    (hR : R+1 ≤ n) (ht : (k:ℝ)*h = 1) :
    let p := List.replicate k q
    (B.bill (periodBudget r) p (B.extended R p):ℝ) ≤
      returnBound (tariff r (periodBudget r) L) n m k P 1 := by
  obtain ⟨hp,l,hd,_,hr,_⟩ := x
  have hc : l.length ≤ k*n := by
    rw [← Timeline.length_gaps,hr.1,repeatBlock_length,cluster_length]
    exact Nat.mul_le_mul_left _ hR
  have hs := hp.2.2
  rw [List.length_replicate (a:=h),List.sum_replicate,nsmul_eq_mul,ht] at hs
  exact combined (s:=periodBudget r) zero_le_one hd (B.extended_admitted _ _) hr.2.1 hc hs

end CoulombDynamics.Uniform.Clock
