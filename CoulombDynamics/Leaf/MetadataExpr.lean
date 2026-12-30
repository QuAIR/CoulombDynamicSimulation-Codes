module

public import CoulombDynamics.Leaf.Metadata

/-!
# Arithmetic formulas for one position

Flags, ordinals, charges and coordinates are read from the
same metadata format for either a window or a scanned cache.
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

theorem n_le (hr : r.records n ≤ 2^t) (hw : b+t+2 ≤ w) : n ≤ 2^w := by
  rw [ScalarSample.records,recordCount_eq] at hr
  exact (show n ≤ 2^t by omega).trans (Nat.pow_le_pow_right (by decide) (by omega))

def occupied (h : Bus E a (fun x => metadata r w (z x))) :
    Flag E a (fun x => (z x).isSome) :=
  (h (.inl ())).congr (fun _ => present_metadata _ _)

def isElectron (h : Bus E a (fun x => metadata r w (z x))) :
    Flag E (2*a+7) (fun x => (marker r.table (z x)).electron) :=
  (((h (.inl ())).and (h (.inr (.inl ()))).not).mono
    (show _ ≤ 2*a+7 by omega)).congr (fun x => electron_metadata _ _)

def metadataCost (b w a : ℕ) := 8*a + 8*wordCost w a + 4*b + 80

def charge (h : Bus E a (fun x => metadata r w (z x)))
    (hr : r.records n ≤ 2^t) (hw : b+t+2 ≤ w) :
    Scalar E (metadataCost b w a) (fun x => (marker r.table (z x)).charge) := by
  have hu : Bus E a (fun x => Source.readNum (metadata r w (z x))) :=
    h.wire (fun i => .inr (.inr (.inr (.inl i))))
  have hd : Bus E a (fun x => Source.readDen (metadata r w (z x))) :=
    h.wire (fun i => .inr (.inr (.inr (.inr (.inl i)))))
  have he := (h (.inl ())).and (h (.inr (.inl ()))).not
  refine ((Scalar.choose he (Scalar.one E) (hu.word.scalar.div hd.word.scalar).neg).mono ?_).congr ?_
  · unfold metadataCost; omega
  · intro x
    rw [← charge_metadata r (z x) hr hw]
    by_cases hp : electron (metadata r w (z x))
    · exact (ite_eq_left hp).trans (ite_eq_left hp).symm
    · exact (ite_eq_right hp).trans (ite_eq_right hp).symm

def location (h : Bus E a (fun x => metadata r w (z x))) (hw : b+2 ≤ w) (k : Fin 3) :
    Scalar E (metadataCost b w a) (fun x => (marker r.table (z x)).location k) := by
  have hu : Bus E a (fun x => Source.readCoord (metadata r w (z x)) k) :=
    h.wire (fun i => .inr (.inr (.inr (.inr (.inr (k,i))))))
  have hd := ((NatField.bounded E (2^b) le_rfl).scalar)
  refine ((hu.signed.scalar.div hd).mono ?_).congr ?_
  · unfold metadataCost; omega
  · intro x
    rw [← location_metadata r (z x) hw k,gridValue]
    simp

def marked (h : ∀ i, Bus E a (fun x => stat r (L x) w i))
    (hr : r.records n ≤ 2^t) (hw : b+t+2 ≤ w) :
    Walk.Marked E (metadataCost b w a) (fun x => (L x).marker r.table) := by
  have hh (i) : Bus E a (fun x => metadata r w (item (L x) i)) := h i
  constructor
  · intro i
    refine ((isElectron (hh i)).mono ?_).congr ?_
    · unfold metadataCost; omega
    · intro x; rw [marker_item]
  · intro i
    have huo : Bus E a (fun x => ordinal (stat r (L x) w i)) :=
      (h i).wire (fun j => .inr (.inr (.inl j)))
    refine (huo.word.mono ?_).congr ?_
    · unfold metadataCost; omega
    · intro x
      rw [stat,ordinal_metadata r _ (n_le hr hw),marker_item]
  · intro i
    exact (charge (hh i) hr hw).congr (fun _ => by rw [marker_item])
  · intro i k
    exact (location (hh i) (by omega) k).congr (fun _ => by rw [marker_item])

end Payload
end CoulombDynamics.Leaf
