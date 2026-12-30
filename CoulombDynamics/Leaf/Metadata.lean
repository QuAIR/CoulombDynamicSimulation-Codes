module

public import CoulombDynamics.Leaf.Payload

/-!
# Metadata decoder identities

Unused metadata have the all-zero encoding. The arithmetic
uses total division, so an absent position has charge zero
despite its zero denominator.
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

variable {n m g q w b t : ℕ} {p : Parameters} {T : ℝ} (r : ScalarSample p T b)
  (a : Option (Label n r.Replica))

def present (u : Bits (Window.Position w)) := u (.inl ()) = 1
def electron (u : Bits (Window.Position w)) :=
  present u ∧ ¬u (.inr (.inl ())) = 1

def ordinal (u : Bits (Window.Position w)) : Word w := fun i =>
  u (.inr (.inr (.inl i)))

theorem present_metadata : present (metadata r w a) ↔ a.isSome := by
  rcases a with _ | (i|j) <;> simp [metadata,Window.metadata,present,Window.electron,Source.src]

theorem electron_metadata : electron (metadata r w a) ↔ (marker r.table a).electron := by
  rcases a with _ | (i|j) <;>
    simp [metadata,Window.metadata,present,electron,Window.electron,Source.src,marker,Marker.ofLabel]

theorem ordinal_metadata (hn : n ≤ 2^w) :
    value (ordinal (metadata r w a)) = (marker r.table a).ordinal := by
  rcases a with _ | (i|j)
  · exact value_zero _
  · change value (digits w i.val) = i.val
    exact (value_digits _ _).trans (Nat.mod_eq_of_lt (i.isLt.trans_le hn))
  · exact value_zero _

theorem charge_metadata (hr : r.records n ≤ 2^t) (hw : b+t+2 ≤ w) :
    (if electron (metadata r w a) then (1:ℝ) else
      - ((value (Source.readNum (metadata r w a)) : ℝ) /
        value (Source.readDen (metadata r w a)))) = (marker r.table a).charge := by
  rw [if_congr (electron_metadata _ _) rfl rfl]
  rcases a with _ | (i|j)
  · change (if false then (1:ℝ) else -((value (0 : Word w) : ℝ) / value (0 : Word w))) = 0
    simp
  · exact ite_eq_left rfl
  · rw [ite_eq_right (show ¬(marker r.table (some (Sum.inr j : Label n _))).electron by simp [marker,Marker.ofLabel])]
    change - ((value (Source.readNum (Source.src r w j)) : ℝ) /
      value (Source.readDen (Source.src r w j))) = -r.table.value j
    rw [Source.exact_num r hr hw,Source.exact_den r hr hw,Source.value_eq]

theorem location_metadata (hw : b+2 ≤ w) (k : Fin 3) :
    gridValue b (signedValue (Source.readCoord (metadata r w a) k)) =
      (marker r.table a).location k := by
  rcases a with _ | (i|j)
  · change gridValue b (signedValue (0 : Bits (Signed w))) = 0
    rw [Expr.signed_zero]; simp [gridValue]
  · change gridValue b (signedValue (0 : Bits (Signed w))) = 0
    rw [Expr.signed_zero]; simp [gridValue]
  · change gridValue b (signedValue (Source.readCoord (Source.src r w j) k)) =
      r.table.position j k
    rw [Source.exact_coord _ hw,Source.coordinate_eq]

end Payload
end CoulombDynamics.Leaf
