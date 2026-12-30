module

public import CoulombDynamics.Leaf.BranchInput

/-!
# Storage interface for a single query

An access proof supplies formulas for the count and multiplicity,
the selected metadata and records, and the result of scattering
updated records. No simulated matrix is part of this interface.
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

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}


open CoulombDynamics.Uniform
namespace Branch

variable {X : Type*} {D I : Type} {E : X → I → ℤ} {a H ℓ : ℕ}
  {B : X → Branch z r n m g q w d s} {v v' : X → Bits D}
  {u δ : ℝ} {h : 0 < r.beta} {y : X → Config n m g}

variable {c l R t : ℕ}

abbrev Encoded (E : X → I → ℤ) (H a : ℕ) (B : X → Branch z r n m g q w d s) :=
  Request.Encoded E (loadCost H q a) (fun x => (B x).request) (fun x => (B x).count)
    (fun x => (B x).den)

abbrev Loaded (E : X → I → ℤ) (R c : ℕ) (B : X → Branch z r n m g q w d s) :=
  Payload.Loaded E c r R (fun x => (B x).focus) (fun x => (B x).config)

def storeCost (H c : ℕ) := Payload.Loaded.writeCost (span H) c 1

structure Access (H R a c l : ℕ) (B : X → Branch z r n m g q w d s)
    (v v' : X → Bits D) (y : X → Config n m g) where
  count : ∀ {I : Type} {E : X → I → ℤ}, Bus E 1 v → NatField E a (fun x => (B x).count)
  den : ∀ {I : Type} {E : X → I → ℤ}, Bus E 1 v → NatField E a (fun x => (B x).den)
  fetch : ∀ {I : Type} {E : X → I → ℤ}, Bus E 1 v → Encoded E H a B → Loaded E R c B
  store : ∀ {I : Type} {E : X → I → ℤ}, Bus E 1 v → Encoded E H a B →
    (∀ i, Bus E (storeCost H c) (fun x => Payload.data (B x).focus (y x) i)) → Bus E l v'

namespace Access
variable (ha : Access H R a c l B v v' y) (hs : Shape r n m q w d s H)
include ha hs

def encoded (hx : Input E B v) : Encoded E H a B :=
  hx.encoded hs (ha.count hx.fields) (ha.den hx.fields)

def loaded (hx : Input E B v) : Loaded E R c B :=
  ha.fetch hx.fields (ha.encoded hs hx)

def describe (hx : Input E B v) :
    Walk.Located E (Request.Encoded.cardCost q (loadCost H q a) + c)
      (fun i => (B i).focus) := by
  have hr : Request.Encoded E _ _ _ _ := ha.encoded hs hx
  have hv : Payload.Loaded E c r R _ _ := ha.loaded hs hx
  have ht (i : X) : (B i).focus.Serial := Lookup.serial _ _ _ ((B i).request.selected_le _)
  exact hr.located (C:=fun i => (B i).catalog) (e:=fun i => (B i).embedding) (hv.valid ht)

def update (hx : Input E B v)
    (hm : ∀ i, (B i).Moves h u δ (y i))
    (hv : Timer.Vectors E 1 (fun i => (B i).focus.velocity (y i))) : Bus E l v' := by
  have hu : Payload.Loaded E c r R _ _ := ha.loaded hs hx
  exact ha.store hx.fields (ha.encoded hs hx)
    (hu.updated hs.grid.cutoff hs.field (fun i => (hm i).respects) hv)

end Access

end Branch
end CoulombDynamics.Leaf
