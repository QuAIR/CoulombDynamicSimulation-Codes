module

public import CoulombDynamics.Leaf.ReadPacket

/-!
# Writing transfer registers to the same tape

The movement writes only the two mutable fields of each node.
All path metadata and unused fields are copied verbatim.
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


variable {r : X → Reel m}

def writeCost (H a b : ℕ) := a + digitCost H b

def OnReel.transfer_bus (hb : Bounds m J q H) (h : OnReel E b q r)
    {i : ℕ} (hi : i < q) :
    Bus E (digitCost H b) (fun s => (transfer m).symm (r s i)) :=
  pair_bus.mpr ⟨integer_write hb.shell (h.shell i hi),integer_write hb.slot (h.slot i hi)⟩

def high_write {x : X → Paths m J q} (hb : Bounds m J q H)
    (h : Bus E a (fun s => (high m J q).symm (x s))) (hr : OnReel E b q r) :
    Bus E (writeCost H a b) (fun s => (high m J q).symm
      ((Packet.fromHigh (x s)).pattern.paths (Packet.fromHigh (x s)).order (r s))) := by
  have h' := h.mono (Nat.le_add_right a (digitCost H b))
  refine pair_bus.mpr ⟨(pair_bus.mp h').1,rows_bus.mpr (fun i => ?_)⟩
  have hi : 0+i.val < q := by omega
  have hu := pair_bus.mp (node_bus h' (0+i.val) hi)
  have hc := pair_bus.mp hu.2
  have ht := pair_bus.mp hc.2
  have hj := pair_bus.mp ht.2
  have hv := pair_bus.mp hj.2
  have hz := (hr.transfer_bus hb hi).mono (Nat.le_add_left _ a)
  exact pair_bus.mpr ⟨hu.1,pair_bus.mpr ⟨hc.1,pair_bus.mpr ⟨ht.1,pair_bus.mpr
    ⟨hj.1,pair_bus.mpr ⟨hv.1,hz⟩⟩⟩⟩⟩

def initial_write {x : X → BarePaths m q} (hb : Bounds m J q H) (hq : 1 ≤ q)
    (h : Bus E a (fun s => (initial m q).symm (x s))) (hr : OnReel E b q r) :
    Bus E (writeCost H a b) (fun s => (initial m q).symm
      (fetch (Packet.fromBare J (x s)).pattern.pair 0 1,r s 0)) := by
  refine pair_bus.mpr ⟨?_,(hr.transfer_bus hb (i:=0) hq).mono (Nat.le_add_left _ a)⟩
  exact rows_bus.mpr (fun _ => (rows_bus.mp (pair_bus.mp h).1 0).mono (Nat.le_add_right _ _))

def write {z : FinalTime.Stage} {x : X → Rates.Inner z m J q}
    (hb : Bounds m J q H) (hq : 1 ≤ q)
    (h : Bus E a (fun s => (Rates.read z m J q).symm (x s))) (hr : OnReel E b q r) :
    Bus E (writeCost H a b) (fun s => (Rates.read z m J q).symm
      ((Packet.unpack z (x s)).view z (r s))) := by
  cases z with
  | bare => exact initial_write hb hq h hr
  | rotation | central => exact high_write hb h hr

end Tape
end CoulombDynamics.Leaf
