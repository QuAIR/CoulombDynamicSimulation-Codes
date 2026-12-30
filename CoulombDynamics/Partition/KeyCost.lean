module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.KeyColor

/-!
# Per-row cost of computing a color
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ControlWord

open Execution Workspace Workspace.Network ColorWord Natural Seed

variable {N Q P w : ℕ}

def idCost (K : ℕ) := 26*(K+1)^2+156*(K+1)+21

def sampleCost (d k w : ℕ) := w+d+w+k*d + Seed.BinaryField.networkCost d k + (d+k*d) + w+d

def probeCost (d k K : ℕ) := (k*d+K+3) + idCost K + (k*d+K+3)

def tintCost (d k K w : ℕ) :=
  w + K * (probeCost d k K + sampleCost d k w + w^2 + 28*w + 1)

theorem bus_card (S : Type) [Fintype S] (K : ℕ) :
    Fintype.card (Bus S K) = Fintype.card S + K + 3 := by
  simp [Bus,SignalPlan.Signal]
  omega

theorem seed_card (N Q P : ℕ) :
    Fintype.card (SeedWires N Q P) = 2*Q*P*(commonField N Q).digits := by
  simp [SeedWires,Fintype.card_prod]

theorem internal_card (N Q P : ℕ) :
    Fintype.card (Internal N Q P) = 2*Q*P*(commonField N Q).digits + innerCount Q + 3 := by
  rw [bus_card,seed_card]

theorem sample_size (N Q P w : ℕ) (i : Fin (innerCount Q)) :
    (sample N Q P w i).size ≤ sampleCost (commonField N Q).digits (2*Q*P) w := by
  simp only [sample,args,size_thenNet,size_fork,size_resize,size_route,BinaryField.Input,
    SeedWires,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,sampleCost]
  have h := (commonField N Q).size_site (2*Q*P) (palette Q i)
  omega

theorem matches_size (N Q P w : ℕ) (i : Fin (innerCount Q)) :
    (matchesNode N Q P w i).size ≤ probeCost (commonField N Q).digits (2*Q*P) (innerCount Q) := by
  rw [matchesNode,size_thenNet,size_route,internal_card]
  exact Nat.add_le_add_right (Nat.add_le_add_left (identify_size _ _) _) _

theorem tint_size (N Q P w : ℕ) :
    (tint N Q P w).size ≤ tintCost (commonField N Q).digits (2*Q*P) (innerCount Q) w := by
  have h := Row.size_choose _ _ (Address.entries _)
    (matches_size N Q P w) (sample_size N Q P w)
  simpa only [Fintype.card_fin,Address.length,tintCost,tint] using h

end CoulombDynamics.Partition.ControlWord
