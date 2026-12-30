module

public import CoulombDynamics.Leaf.PolynomialEngine

/-!
# Polynomial costs of the time grid and recovery

Sorting the time points, advancing the counter and recovering the
postselected block add polynomially many gates and work wires.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace BoundedBy

variable {X : Type*} {K : X → ℕ}

def layout_advanceGates {s p : X → ℕ}
    (hs : BoundedBy K s) (hp : BoundedBy K p) :
    BoundedBy K (fun x => Layout.advanceGates (s x) (p x)) :=
  add (add (add (mul (const 288) (pow hp 2)) (mul (const 1584) hp)) (mul (const 10) hs)) (const 146)

def workspace_Sampling_tallyCost {p b : X → ℕ}
    (hp : BoundedBy K p) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Workspace.Sampling.tallyCost (p x) (b x)) :=
  add (add hp (const 1)) (mul (add hp (const 1)) (add (add (add (add (add (add (mul (const 8) (add
    hp (const 1))) (mul (const 13) (pow hb 2))) (mul (const 76) hb)) (const 19)) (mul (const 13)
    (pow (add hp (const 1)) 2))) (mul (const 87) (add hp (const 1)))) (const 7)))

def workspace_Sampling_aboveCost {p b : X → ℕ}
    (hp : BoundedBy K p) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Workspace.Sampling.aboveCost (p x) (b x)) :=
  add (add (add (add hp (const 1)) (workspace_Sampling_tallyCost hp hb)) (add (add (mul (const 13)
    (pow (add hp (const 1)) 2)) (mul (const 72) (add hp (const 1)))) (const 7))) (add (add hp
    (const 1)) (add hp (const 1)))

def workspace_Sampling_rowCost {p b : X → ℕ}
    (hp : BoundedBy K p) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Workspace.Sampling.rowCost (p x) (b x)) :=
  add (add (add (add (add (mul (const 2) (workspace_Sampling_aboveCost hp hb)) (const 12)) hb) (pow
    hb 2)) (mul (const 22) hb)) (const 1)

def workspace_Sampling_stepCost {p b : X → ℕ}
    (hp : BoundedBy K p) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Workspace.Sampling.stepCost (p x) (b x)) :=
  add (mul (const 8) (add hp (const 1))) (add hb (mul (add hp (const 1)) (workspace_Sampling_rowCost
    hp hb)))

def query_stepBound {p b gates : X → ℕ}
    (hp : BoundedBy K p) (hb : BoundedBy K b) (hgates : BoundedBy K gates) :
    BoundedBy K (fun x => Query.stepBound (p x) (b x) (gates x)) :=
  add (mul (const 2) (workspace_Sampling_stepCost hp hb)) (mul (const 5) (add hgates (mul (const 2)
    hb)))

def layout_positionGates {s p b gates : X → ℕ}
    (hs : BoundedBy K s) (hp : BoundedBy K p) (hb : BoundedBy K b) (hgates : BoundedBy K gates) :
    BoundedBy K (fun x => Layout.positionGates (s x) (p x) (b x) (gates x)) :=
  add (layout_advanceGates hs hp) (query_stepBound hp hb hgates)

def layout_rejectCost {p c : X → ℕ}
    (hp : BoundedBy K p) (hc : BoundedBy K c) :
    BoundedBy K (fun x => Layout.rejectCost (p x) (c x)) :=
  add (const 1) (mul (add hp (const 1)) (add (add (mul (const 26) (pow hc 2)) (mul (const 152) hc))
    (const 30)))

def layout_unitGates {s p b c gates : X → ℕ}
    (hs : BoundedBy K s) (hp : BoundedBy K p) (hb : BoundedBy K b) (hc : BoundedBy K c)
    (hgates : BoundedBy K gates) :
    BoundedBy K (fun x => Layout.unitGates (s x) (p x) (b x) (c x) (gates x)) :=
  add (mul (const 2) (add (add hp (const 1)) (add (mul (add hp (const 1)) hb) hc))) (add (mul (add
    hp (const 1)) (layout_positionGates hs hp hb hgates)) (add (mul (const 2) (layout_rejectCost hp
    hc)) (const 5)))

def layout_extraWidth {s p b c : X → ℕ}
    (hs : BoundedBy K s) (hp : BoundedBy K p) (hb : BoundedBy K b) (hc : BoundedBy K c) :
    BoundedBy K (fun x => Layout.extraWidth (s x) (p x) (b x) (c x)) :=
  add hs (add hp (add (const 1) (add (add hp (const 1)) (add (mul (add hp (const 1)) hb) hc))))

def layout_segmentGates {s p b c gates : X → ℕ}
    (hs : BoundedBy K s) (hp : BoundedBy K p) (hb : BoundedBy K b) (hc : BoundedBy K c)
    (hgates : BoundedBy K gates) :
    BoundedBy K (fun x => Layout.segmentGates (s x) (p x) (b x) (c x) (gates x)) :=
  add (add (mul (const 3) (layout_unitGates hs hp hb hc hgates)) (mul (const 20) (layout_extraWidth
    hs hp hb hc))) (const 10)

def query_gates {a b q length : X → ℕ}
    (ha : BoundedBy K a) (hb : BoundedBy K b) (hq : BoundedBy K q) (hlength : BoundedBy K length) :
    BoundedBy K (fun x => Query.gates (a x) (b x) (q x) (length x)) :=
  layout_segmentGates (add hb ha) (add hq (const 4)) hb (add hq (const 4)) hlength

def layout_advanceWidth {s p : X → ℕ}
    (hs : BoundedBy K s) (hp : BoundedBy K p) :
    BoundedBy K (fun x => Layout.advanceWidth (s x) (p x)) :=
  add (add (add (mul (const 24) (pow hp 2)) (mul (const 133) hp)) hs) (const 13)

def layout_positionWidth {s p b : X → ℕ}
    (hs : BoundedBy K s) (hp : BoundedBy K p) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Layout.positionWidth (s x) (p x) (b x)) :=
  add (layout_advanceWidth hs hp) (add (add (const 1) hb) (workspace_Sampling_stepCost hp hb))

def layout_unitWidth {s p b c : X → ℕ}
    (hs : BoundedBy K s) (hp : BoundedBy K p) (hb : BoundedBy K b) (hc : BoundedBy K c) :
    BoundedBy K (fun x => Layout.unitWidth (s x) (p x) (b x) (c x)) :=
  add (mul (add hp (const 1)) (layout_positionWidth hs hp hb)) (add (const 1) (layout_rejectCost hp
    hc))

def layout_segmentWidth {s p b c : X → ℕ}
    (hs : BoundedBy K s) (hp : BoundedBy K p) (hb : BoundedBy K b) (hc : BoundedBy K c) :
    BoundedBy K (fun x => Layout.segmentWidth (s x) (p x) (b x) (c x)) :=
  add (add (mul (const 3) (layout_unitWidth hs hp hb hc)) (mul (const 3) (layout_extraWidth hs hp hb
    hc))) (const 2)

def query_width {a b q : X → ℕ}
    (ha : BoundedBy K a) (hb : BoundedBy K b) (hq : BoundedBy K q) :
    BoundedBy K (fun x => Query.width (a x) (b x) (q x)) :=
  layout_segmentWidth (add hb ha) (add hq (const 4)) hb (add hq (const 4))

end BoundedBy
end CoulombDynamics.Leaf
