module

public import CoulombDynamics.Leaf.Builder
public import CoulombDynamics.Leaf.ScalarFormula

/-!
# Constructing commutators without duplicating the pending path

The new child appears under two disjoint guards. The existing
subpath occurs once, so repeated brackets increase the program
length additively in the sizes of the new children.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr CoulombDynamics.Leaf.Formula
namespace Walk

variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d j m q : ℕ}
  {U W : X → Walk m (Position q)} {A : X → Prop} {p : X → Polar} {v : X → ℝ}

@[simp] theorem times_one (W : Walk m (Position q)) : W.times 1 = W :=
  (times_eq W 1).trans (follow_skip W)

namespace Builds

variable {i : X → Fin 2} {l : ℕ}

def bracket (h : Builds E a b U) (g : Builds E a d W)
    (hd : Flag E j (fun x => i x = 0)) :
    Builds E a (b+2*d+32*j+150) (fun x => (U x).bracket (W x) (i x)) := by
  have hc := ((g.guard hd).follow h).follow (g.guard hd.not)
  have hs := Scalar.choose hd (Scalar.two E) (Scalar.two E).neg
  refine ((hc.times hs).mono (by omega)).congr ?_
  intro x
  rw [bracket_eq]
  by_cases hx : i x = 0 <;> simp [hx]

def insert (h : Builds E a b U) (g : Builds E a d W)
    (hd : Flag E j (fun x => i x = 0)) (ha : Flag E l A) :
    Builds E a (b+2*d+32*j+32*l+300)
      (fun x => if A x then (W x).bracket (U x) (i x) else U x) := by
  have hc := ((g.guard (ha.and hd.not)).follow h).follow (g.guard (ha.and hd))
  have hs := Scalar.choose ha (Scalar.choose hd (Scalar.two E) (Scalar.two E).neg)
    (Scalar.one E)
  refine ((hc.times hs).mono (by omega)).congr ?_
  intro x
  by_cases hx : A x
  · by_cases hy : i x = 0 <;> simp [bracket_eq,hx,hy]
  · simp [hx]

def stop (E : X → I → ℤ) (a : ℕ) :
    Builds E a 13 (fun _ => Walk.stop (m:=m) (α:=Position q)) :=
  Builds.emit (Scalar.zero E).weight

end Builds
end Walk
end CoulombDynamics.Leaf
