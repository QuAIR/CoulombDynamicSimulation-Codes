module

public import CoulombDynamics.Leaf.CachePass
public import CoulombDynamics.Leaf.KeyNetwork

/-!
# Fixed overhead of the serialized direct loader

The address decoder operates on logarithmic words, even when the
array itself is exponentially larger than those words.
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
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

open BoundedBy

namespace BoundedBy

variable {X : Type*} {K R D L q H : X → ℕ}

def binary (hq : BoundedBy K q) :
    BoundedBy K (fun x => binarySize (q x+1)) := by
  apply (walk_codeCount hq).mono
  intro x
  exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2)

def bus_cost (hd : BoundedBy K D) (ha : BoundedBy K L) :
    BoundedBy K (fun x => Bus.circuitCost (D x) (L x)) := by
  have hw := ha.add (const 1)
  have hn := expr_nodeCost hw (((hw.pow 2).add (mul (const 24) hw)).add (const 3))
  have ht := (ha.mul hn).add (((mul (const 169) (hw.pow 2)).add
    (mul (const 1014) hw)).add (const 289))
  exact hd.mul (((ht.add (add (const 1) hw)).add hd).add (const 3))

def direct_keys (hH : BoundedBy K H) (hq : BoundedBy K q) (hR : BoundedBy K R) :
    BoundedBy K (fun x => Direct.addressCost (H x) (q x) (R x)) := by
  have hv := branch_loadCost hH hq (hH.add (const 1))
  have ht := (request_Encoded_activeCost hq hv).add (request_Encoded_indexCost hq hv)
  exact bus_cost ((binary hq).mul hR)
    (formula_digitCost hR ((ht.add (hH.add (const 1))).add (const 2)))

def quantumRate (hR : BoundedBy K R) (hd : BoundedBy K D) (hl : BoundedBy K L) :
    BoundedBy K (fun x => Pass.quantumRate (R x) (D x) (L x)) := by
  have ht := ((mul (const 10) hR).add (const 2)).add (mul (const 5) (mul (const 3) hd))
  exact ((ht.add hl).add (const 1)).add (hl.mul ht)

def sourceRate (hR : BoundedBy K R) (hd : BoundedBy K D) (hl : BoundedBy K L) :
    BoundedBy K (fun x => Pass.sourceRate (R x) (D x) (L x)) := by
  have ht := ((mul (const 10) hR).add (const 2)).add (mul (const 5) hd)
  exact ((ht.add hl).add (const 1)).add (hl.mul ht)

def position (hR : BoundedBy K R) :
    BoundedBy K (fun x => Fintype.card (Window.Position (R x))) := by
  apply (add (const 5) (mul (const 6) hR)).mono
  intro x
  rw [Window.position_count]

end BoundedBy
end CoulombDynamics.Leaf
