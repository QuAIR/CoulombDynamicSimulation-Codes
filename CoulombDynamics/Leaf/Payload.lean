module

public import CoulombDynamics.Leaf.CacheFields
public import CoulombDynamics.Leaf.Source

/-!
# The two payloads of one cached position

A single optional label determines both the immutable source
metadata and the quantum payload. The latter is zero for a
source and for a missing position.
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


def item : Option (Label n σ) := if L.selected i then some (L.read i) else none

def quantum (x : Config n m g) : Option (Label n σ) → Bits (RecordWires m g)
  | some (.inl j) => recordCode m g (x j)
  | _ => 0

def marker (S : Charges σ) : Option (Label n σ) → Marker
  | some a => Marker.ofLabel S a
  | none => ⟨false,0,0,0⟩

def velocity (x : Config n m g) : Option (Label n σ) → Lattice
  | some (.inl j) => idx (x j).1
  | _ => 0

theorem item_some (a : Label n σ) : item L i = some a ↔ L.selected i ∧ L.read i = a := by
  by_cases h : L.selected i <;> simp [item,h]

theorem item_valid (h : L.Serial) : (item L i).isSome ↔ L.valid i := by
  have he : L.selected i ↔ L.valid i := ⟨And.left,fun h' => ⟨h',h.mem h'⟩⟩
  simp [item,he]

@[simp] theorem marker_item (S : Charges σ) : marker S (item L i) = L.marker S i := by
  by_cases h : L.selected i <;> simp [item,marker,Lookup.marker,h]

@[simp] theorem velocity_item : velocity x (item L i) = L.velocity x i := by
  by_cases h : L.selected i
  · cases he : L.read i <;> simp [item,velocity,Lookup.velocity,h,he]
  · simp [item,velocity,Lookup.velocity,h]

theorem legal : Walk.Legal m (L.velocity x) := by
  intro i
  rw [← velocity_item]
  cases item L i with
  | none => simp [velocity]
  | some j =>
    cases j with
    | inl j => exact boxRadius_idx_le _
    | inr a => simp [velocity]

variable {p : Parameters} {T : ℝ} (r : ScalarSample p T b)
    {pack' : Label n r.Replica → V} {s' : Finset V}
    (L' : Lookup (Position q) pack' s')

def metadata (w : ℕ) (a : Option (Label n r.Replica)) := Window.metadata (Source.src r w) a

def stat (w : ℕ) (i : Position q) := metadata r w (item L' i)

def data (i : Position q) := quantum x (item L i)

end Payload
end CoulombDynamics.Leaf
