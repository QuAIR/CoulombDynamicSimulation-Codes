module

public import CoulombDynamics.Leaf.PayloadMotion

/-!
# Joint digital representation of cached positions

A loaded channel supplies a pair of bit vectors per position.
The final channel needs no further source information and reuses
the initial spin bits.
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

variable {n m g q w b t : ℕ} {p : Parameters} {T : ℝ} {r : ScalarSample p T b}
  {X : Type*} {I : Type} {E : X → I → ℤ} {a : ℕ} {z : X → Option (Label n r.Replica)}
  {V : X → Type} {pack : ∀ x, Label n r.Replica → V x} {s : ∀ x, Finset (V x)}
  {L : ∀ x, Lookup (Position q) (pack x) (s x)}

variable {u H : ℕ} {x y : X → Config n m g}

structure Loaded (E : X → I → ℤ) (a : ℕ) (r : ScalarSample p T b) (w : ℕ)
    {pack : ∀ i, Label n r.Replica → V i} {s : ∀ i, Finset (V i)}
    (L : ∀ i, Lookup (Position q) (pack i) (s i)) (x : X → Config n m g) where
  header : ∀ i, Bus E a (fun j => stat r (L j) w i)
  record : ∀ i, Bus E a (fun j => data (L j) (x j) i)

namespace Loaded

def readCost (H a : ℕ) := 2*a+7 + (wordCost H a + (H+1)+2) + 3

def writeCost (H a u : ℕ) := a + digitCost H (2*a+7 + (2*(u+(H+1)+1)+3)+3)

def valid (h : Loaded E a r w L x) (hs : ∀ i, (L i).Serial) (i : Position q) :
    Flag E a (fun j => (L j).valid i) := by
  have hh : Bus E a (fun j => metadata r w (item (L j) i)) := h.header i
  exact (occupied hh).congr (fun j => item_valid _ _ (hs j))

def electronic (h : Loaded E a r w L x) (i : Position q) :
    Flag E (2*a+7) (fun j => ((L j).marker r.table i).electron) := by
  have hh : Bus E a (fun j => metadata r w (item (L j) i)) := h.header i
  exact (isElectron hh).congr (fun _ => by rw [marker_item])

def vectors (h : Loaded E a r w L x) (hm : m ≤ 2^H) (hl : Nat.clog 2 (2*m+1) ≤ H) :
    Timer.Vectors E (readCost H a) (fun j => (L j).velocity (x j)) := by
  intro i k
  have hh : Bus E a (fun j => axis (data (L j) (x j) i) k) :=
    (h.record i).wire (fun u => .inl (k,u))
  have ho := hh.word.mono (show _ ≤ wordCost H a by unfold wordCost; gcongr)
  have hz := (NatField.small E 0 le_rfl).int
  have ht := ho.int.sub (NatField.bounded E _ hm).int
  refine (Integer.choose (h.electronic i) ht hz).congr ?_
  intro j
  dsimp only
  rw [← decode (L j) i (x j) r.table k]
  by_cases he : ((L j).marker r.table i).electron <;> simp [he]

def updated (h : Loaded E a r w L x) (hm : m ≤ 2^H) (hl : Nat.clog 2 (2*m+1) ≤ H)
    (hy : ∀ j, Respects (pack j) (s j) (x j) (y j))
    (hv : Timer.Vectors E u (fun j => (L j).velocity (y j))) (i : Position q) :
    Bus E (writeCost H a u) (fun j => data (L j) (y j) i) := by
  rintro (⟨k,v⟩|v)
  · have ht := ((hv i k).add (NatField.bounded E _ hm).int).nat
    have hd := NatField.choose (h.electronic i) ht (NatField.small E 0 le_rfl)
    have he : ∀ j, (if ((L j).marker r.table i).electron then
        ((L j).velocity (y j) i k+m).toNat else 0) =
        value (axis (data (L j) (y j) i) k) := fun j => recode (L j) i (y j) r.table k
    have hb := readBits (z:=fun j => axis (data (L j) (y j) i) k)
      (hd.congr (by
        intro j
        rw [← he j]
        by_cases hh : ((L j).marker r.table i).electron <;> simp [hh]))
    refine (hb v).mono ?_
    unfold writeCost
    apply le_add_left
    unfold digitCost
    gcongr
  · refine (((h.record i) (.inr v)).mono (Nat.le_add_right _ _)).congr ?_
    intro j
    dsimp only
    rw [spin (L j) i _ (hy j)]

end Loaded

end Payload
end CoulombDynamics.Leaf
