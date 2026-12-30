module

public import CoulombDynamics.Leaf.MetadataExpr

/-!
# Momentum and spin in the cached records

The electronic offset by the cutoff is applied only on electron
positions. Spin is untouched even at zero momentum.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition
namespace Payload

variable {n m g q w b t : ℕ} {σ V : Type} {pack : Label n σ → V} {s : Finset V}
  (L : Lookup (Position q) pack s) (i : Position q)
  (x : Config n m g)


variable (S : Charges σ)

def axis (u : Bits (RecordWires m g)) (k : Fin 3) : Bits (FieldBits (2*m+1)) :=
  fun j => u (.inl (k,j))

theorem decode (k : Fin 3) :
    (if (L.marker S i).electron then
      ((value (axis (data L x i) k) : ℤ) - m) else 0) = L.velocity x i k := by
  rw [← marker_item,← velocity_item,data]
  rcases item L i with _ | (j|a)
  · exact ite_eq_right (by simp [marker])
  · rw [ite_eq_left (show (marker S (some (Sum.inl j : Label n σ))).electron from rfl)]
    change (value (binaryCode _ ((x j).1 k)) : ℤ) - m = _
    rw [value_binaryCode]
    rfl
  · exact ite_eq_right (by simp [marker,Marker.ofLabel])

theorem recode (k : Fin 3) :
    (if (L.marker S i).electron then (L.velocity x i k + m).toNat else 0) =
      value (axis (data L x i) k) := by
  rw [← marker_item,← velocity_item,data]
  rcases item L i with _ | (j|a)
  · exact (ite_eq_right (by simp [marker])).trans (value_zero _).symm
  · rw [ite_eq_left (show (marker S (some (Sum.inl j : Label n σ))).electron from rfl)]
    change ((↑((x j).1 k).val : ℤ) - m + m).toNat = value (binaryCode _ ((x j).1 k))
    rw [value_binaryCode,sub_add_cancel,Int.toNat_natCast]
  · exact (ite_eq_right (by simp [marker,Marker.ofLabel])).trans (value_zero _).symm

theorem spin {y : Config n m g} (h : Respects pack s x y) (j : FieldBits g) :
    data L x i (.inr j) = data L y i (.inr j) := by
  unfold data
  rcases item L i with _ | (l|a)
  · rfl
  · change binaryCode _ (x l).2 j = binaryCode _ (y l).2 j
    rw [h.spin]
  · rfl

end Payload
end CoulombDynamics.Leaf
