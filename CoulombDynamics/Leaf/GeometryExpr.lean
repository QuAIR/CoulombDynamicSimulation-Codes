module

public import CoulombDynamics.Leaf.SlotCode
public import CoulombDynamics.Leaf.PolarArithmetic

/-!
# Signed arithmetic predicates for local collisions

The relative vector and the kinetic difference branch only on the
endpoint type. The energy window and displacement checks are exact.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model CoulombDynamics.Frame

structure GeometryExpr (I : Type) where
  pair : Condition I
  left : XYZ.Vec I
  right : XYZ.Vec I

namespace GeometryExpr

variable {I : Type} (ρ : I → ℤ) (a : GeometryExpr I)

def read : Geometry := ⟨decide (a.pair.holds ρ),XYZ.read ρ a.left,XYZ.read ρ a.right⟩

def axis : XYZ.Vec I :=
  fun i => a.pair.int (a.left i - a.right i) (a.left i + a.left i)

def factor : Fraction I := a.pair.rat 2 4

def gap (κ : Fraction I) (v : XYZ.Vec I) :=
  let delta := Fraction.integer (XYZ.square (XYZ.out a.axis v)) - Fraction.integer (XYZ.square a.axis)
  κ*delta / a.factor

def test (m r : Natural I) (κ w : Fraction I) (v : XYZ.Vec I) : Condition I :=
  let d := XYZ.radius v
  let h := (Condition.leNat (XYZ.radius (XYZ.add a.left v)) m).both
    (a.pair.implies (Condition.leNat (XYZ.radius (XYZ.sub a.right v)) m))
  (Condition.leNat d (2*m)).both ((Condition.leNat r d).both
    ((Condition.ltNat d (2*r)).both (h.both (Condition.leRat (a.gap κ v).magnitude (w*w)))))

@[simp] theorem axis_value : XYZ.read ρ a.axis = (a.read ρ).axis := by
  funext i
  by_cases h : a.pair.holds ρ <;> simp [axis,XYZ.read,Geometry.axis,read,h]

@[simp] theorem factor_value : Fraction.value ρ a.factor = (a.read ρ).factor := by
  simp [factor,Geometry.factor,read]

@[simp] theorem gap_value (κ : Fraction I) (v : XYZ.Vec I) :
    Fraction.value ρ (a.gap κ v) = (a.read ρ).gap (κ.value ρ) (XYZ.read ρ v) := by
  simp only [gap,Fraction.value_div,Fraction.value_mul,Fraction.value_sub,
    XYZ.square_value,XYZ.read_out,axis_value,factor_value,Geometry.gap,Geometry.changeSq]

theorem test_value (m r : Natural I) (κ w : Fraction I) (v : XYZ.Vec I) :
    (a.test m r κ w v).holds ρ ↔
      (a.read ρ).test (m.value ρ) (r.value ρ) (κ.value ρ) (w.value ρ) (XYZ.read ρ v) := by
  simp only [test,Condition.holds_both,Condition.holds_leNat,Condition.holds_ltNat,
    Condition.holds_implies,Condition.holds_leRat,Fraction.value_magnitude,Fraction.value_mul,
    gap_value,XYZ.radius_value,Natural.value_mul,Natural.value_2,XYZ.read_add,XYZ.read_sub]
  simp [read,Geometry.test,pow_two]

end GeometryExpr

namespace Condition

variable {I : Type}

def fresh (n P i : Natural I) := ltNat i ((P/n)*n)

@[simp] theorem holds_fresh (ρ : I → ℤ) (n P i : Natural I) :
    (fresh n P i).holds ρ ↔ Slots.fresh (n.value ρ) (P.value ρ) (i.value ρ) := by
  simp [fresh,Slots.fresh]

end Condition
end CoulombDynamics.Leaf
