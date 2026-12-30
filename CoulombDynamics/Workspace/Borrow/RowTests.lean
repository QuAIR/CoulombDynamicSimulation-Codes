module

public import CoulombDynamics.Workspace.Borrow.Alignment
public import CoulombDynamics.Workspace.Borrow.Threshold

/-!
# The electron matching controls

The occupancy bit suppresses unused rows. For complete pairs compare
the original packed address with the number of complete pairs. The
singleton, when it exists, is exactly at the boundary address.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Partition
set_option synthInstance.maxSize 16384

abbrev Info (w : ℕ) := Window.Header w ⊕ (Bool × Window.Position w)
abbrev Guide (S w : ℕ) := Fin S × Info w

theorem info_count (w : ℕ) : Fintype.card (Info w) = 13 + 17*w := by
  rw [Fintype.card_sum,Window.header_count,Fintype.card_prod,Fintype.card_bool,
    Window.position_count]
  omega

variable {n W S w : ℕ} {σ : Type}

def occupiedAt (w : ℕ) (i : Fin S) : Guide S w := (i,.inl (.inr (.inr (.inl ()))))
def addressAt (w : ℕ) (i : Fin S) (j : Fin w) : Guide S w :=
  (i,.inl (.inr (.inr (.inr (4,j)))))

def rowCost (w : ℕ) : ℕ := 26*w^2 + 152*w + 40

def rowTest (w : ℕ) : Candidates n S → Routing.Guard (Guide S w) (rowCost w)
  | .inl (i,_) =>
    ⟨(Network.bit (occupiedAt w i)).times
      ((((Network.route (addressAt w i)).fork (Network.constant _ (digits w (n/2)))).thenNet
      (Network.ge w)).negate), by
        simp only [Network.size_times,Network.size_bit,Network.size_negate,Network.size_thenNet,
          Network.size_fork,Network.size_constant,Network.size_route,Fintype.card_sum,
          Fintype.card_fin,rowCost]
        have := Network.size_ge w
        omega⟩
  | .inr (i,_) =>
    ⟨(Network.bit (occupiedAt w i)).times
      (((Network.route (addressAt w i)).fork (Network.constant _ (digits w (n/2)))).thenNet
      (Network.equal w)), by
        simp only [Network.size_times,Network.size_bit,Network.size_thenNet,
          Network.size_fork,Network.size_constant,Network.size_route,Fintype.card_sum,
          Fintype.card_fin,rowCost]
        have := Network.size_equal w
        omega⟩

variable [Fintype σ] (order : σ ≃ Fin (Fintype.card σ))

structure Indexed (e : Fin W ↪ Packed n σ) (y : Bits (Guide S w)) : Prop where
  used (i : Fin S) : y (occupiedAt w i) = 1 ↔ i.val < W
  key (i : Fin S) (hi : i.val < W) :
    y ∘ addressAt w i = digits w ((catalog n order).key (e ⟨i.val,hi⟩)).val

namespace Indexed

variable {order} {e : Fin W ↪ Packed n σ} {y : Bits (Guide S w)}
    (h : Indexed order e y) (hw : Fintype.card (Packed n σ) < 2^w)

theorem boundary (n : ℕ) (σ : Type) [Fintype σ] :
    n/2 ≤ Fintype.card (Packed n σ) := by
  simp [Packed,Frame.Label]
  omega

include h hw in
theorem pair (i : Fin S) (b : Bool) :
    (rowTest (n:=n) w (.inl (i,b))).bit y = 1 ↔
      ∃ hi : i.val < W, ((catalog n order).key (e ⟨i.val,hi⟩)).val < n/2 := by
  simp only [rowTest,Routing.Guard.bit,Network.run_times,bit_mul_one,Network.run_bit,h.used,
    Network.run_negate,flip_eq_one,Network.run_thenNet,Network.run_fork,Network.run_route,
    Network.run_constant,Network.run_ge]
  by_cases hi : i.val < W
  · have hb := (boundary n σ).trans_lt hw
    have hv := ((catalog n order).key (e ⟨i.val,hi⟩)).isLt.trans hw
    simp [hi,h.key i hi,value_digits,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hv]
  simp [hi]

include h hw in
theorem single (i : Fin S) (a : Fin (n%2)) :
    (rowTest (n:=n) w (.inr (i,a))).bit y = 1 ↔
      ∃ hi : i.val < W, ((catalog n order).key (e ⟨i.val,hi⟩)).val = n/2 := by
  simp only [rowTest,Routing.Guard.bit,Network.run_times,bit_mul_one,Network.run_bit,h.used,
    Network.run_thenNet,Network.run_fork,Network.run_route,Network.run_constant,Network.run_equal]
  by_cases hi : i.val < W
  · let v := ((catalog n order).key (e ⟨i.val,hi⟩)).val
    have hb := (boundary n σ).trans_lt hw
    have hv : v < 2^w := ((catalog n order).key (e ⟨i.val,hi⟩)).isLt.trans hw
    have he : digits w v = digits w (n/2) ↔ v = n/2 := by
      rw [← (value_injective _).eq_iff,value_digits,value_digits,
        Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hb]
    simp [hi,h.key i hi,he,v] at *
  simp [hi]

end Indexed
end CoulombDynamics.Workspace.Borrow
