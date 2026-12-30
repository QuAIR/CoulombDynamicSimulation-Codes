module

public import CoulombDynamics.Leaf.FieldBus

/-!
# Extracting the immutable path and transfer registers

The packet fields share a common bound. For a bare path the
unused controls are set to zero and the first transfer pair is
available at every position.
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
namespace Tape
variable {X : Type*} {I A B α β : Type} {E : X → I → ℤ}
  {a b m J q k H : ℕ}


structure OnReel (E : X → I → ℤ) (b q : ℕ) (r : X → Reel m) where
  shell : ∀ i, i < q → NatField E b (fun s => (r s i).1.val)
  slot : ∀ i, i < q → NatField E b (fun s => (r s i).2.val)

structure Extracted (E : X → I → ℤ) (b : ℕ) (T : X → Packet m J q) where
  order : NatField E b (fun s => (T s).order.val)
  path : Walk.Readable E b (fun s => (T s).pattern)
  reel : OnReel E b q (fun s => (T s).reel)

def OnReel.mono {r : X → Reel m} (h : OnReel E a q r) (he : a ≤ b) : OnReel E b q r :=
  ⟨fun i hi => (h.shell i hi).mono he,fun i hi => (h.slot i hi).mono he⟩

def Extracted.mono {T : X → Packet m J q} (h : Extracted E a T) (he : a ≤ b) :
    Extracted E b T := ⟨h.order.mono he,h.path.mono he,h.reel.mono he⟩

def node_bus {x : X → Paths m J q} (h : Bus E a (fun s => (high m J q).symm (x s)))
    (i : ℕ) (hi : i < q) : Bus E a (fun s => (node m J q).symm (Packet.item (x s).2 i)) := by
  simpa only [Packet.item,dite_eq_left hi] using (rows_bus.mp (pair_bus.mp h).2 ⟨i,hi⟩)

def high_read {x : X → Paths m J q} (hb : Bounds m J q H)
    (h : Bus E a (fun s => (high m J q).symm (x s))) :
    Extracted E (readCost H a) (fun s => Packet.fromHigh (x s)) := by
  have hr : Formula.wordCost H a ≤ readCost H a := by unfold readCost; omega
  have hd : a+4 ≤ readCost H a := by unfold readCost; omega
  have hu i hi := pair_bus.mp (node_bus h i hi)
  have hc i hi := pair_bus.mp (hu i hi).2
  have ht i hi := pair_bus.mp (hc i hi).2
  have hj i hi := pair_bus.mp (ht i hi).2
  have hv i hi := pair_bus.mp (hj i hi).2
  have hz i hi := pair_bus.mp (hv i hi).2
  exact ⟨(integer_bus hb.order (pair_bus.mp h).1).mono hr,
    ⟨fun i hi => point_read hb.index (pair_bus.mp (hu i hi).1).1,
      fun i hi => point_read hb.index (pair_bus.mp (hu i hi).1).2,
      fun i hi => (integer_bus hb.band (hj i hi).1).mono hr,
      fun i hi => (flag_bus (hv i hi).1).mono hd,
      fun i hi => (flag_bus (ht i hi).1).mono hd,
      fun i hi => (integer_bus hb.index (hc i hi).1).mono hr⟩,
    ⟨fun i hi => (integer_bus hb.shell (hz i hi).1).mono hr,
      fun i hi => (integer_bus hb.slot (hz i hi).2).mono hr⟩⟩

def initial_read {x : X → BarePaths m q} (hb : Bounds m J q H)
    (h : Bus E a (fun s => (initial m q).symm (x s))) :
    Extracted E (readCost H a) (fun s => Packet.fromBare J (x s)) := by
  have hr : Formula.wordCost H a ≤ readCost H a := by unfold readCost; omega
  have hu := pair_bus.mp (rows_bus.mp (pair_bus.mp h).1 0)
  have hv := pair_bus.mp (pair_bus.mp h).2
  have he : 1 ≤ readCost H a := by unfold readCost; omega
  have hz := (NatField.small E 0 le_rfl).mono he
  have ht := (Flag.literal E ((0 : Fin 2) = 0)).mono he
  exact ⟨hz,⟨fun _ _ => point_read hb.index hu.1,fun _ _ => point_read hb.index hu.2,
    fun _ _ => hz,fun _ _ => ht,fun _ _ => ht,fun _ _ => hz⟩,
    ⟨fun _ _ => (integer_bus hb.shell hv.1).mono hr,
      fun _ _ => (integer_bus hb.slot hv.2).mono hr⟩⟩

def extract {z : FinalTime.Stage} {x : X → Rates.Inner z m J q} (hb : Bounds m J q H)
    (h : Bus E a (fun s => (Rates.read z m J q).symm (x s))) :
    Extracted E (readCost H a) (fun s => Packet.unpack z (x s)) := by
  cases z with
  | bare => exact initial_read hb h
  | rotation | central => exact high_read hb h

end Tape
end CoulombDynamics.Leaf
