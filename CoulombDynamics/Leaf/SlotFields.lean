module

public import CoulombDynamics.Leaf.Coordinates

/-!
# Coordinate fields of arithmetic shell registers

The transverse square and the square-root bound are computed before
checking legality. Their formulas include the clipped floor at zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model CoulombDynamics.Leaf.Expr
open XYZ

namespace SlotFields

variable {I : Type} {d : ℕ}

def offset (r : Natural I) (B : Fraction I) :=
  Natural.floor (2*B / r.fraction) + 1

def block (r : Natural I) (B : Fraction I) := (4*r)^2 * offset r B

def count (nw : Condition I) (r : Natural I) (B : Fraction I) :=
  nw.nat (3*(2*block r B)) ((4*r)^3)

def side (r : Natural I) (B : Fraction I) (i : Natural I) := i % (2*block r B)

def axis (r : Natural I) (B : Fraction I) (i : Natural I) := (i / (2*block r B)) % 3

def coordinates (r i : Natural I) (d : ℕ) : Vec I d :=
  fun j => ((i / (4*r)^j.val) % (4*r)).term - 2*r.term

def transverse (r : Natural I) (B : Fraction I) (i : Natural I) : Vec I 2 :=
  coordinates r (side r B i % block r B / offset r B) 2

def upper (u : Vec I) (B : Fraction I) (a : Natural I) (v : Vec I 2) :=
  let t := out (omitAxis a u) v
  (Natural.floor (Fraction.integer (square u) + B - Fraction.integer (squareTwo t))).sqrt

def signOffset (r : Natural I) (B : Fraction I) (i z : Natural I) :=
  (Condition.eqNat (side r B i / block r B) 1).int z.term (-z.term)

def half (x : Expr I) := floorDiv x 2

variable (ρ : I → ℤ) (r : Natural I) (B : Fraction I) (i : Natural I)

@[simp] theorem offset_value :
    (offset r B).value ρ = offsetCount (r.value ρ) (B.value ρ) := by
  simp [offset,offsetCount]

@[simp] theorem block_value :
    (block r B).value ρ = SlotMath.blockSize (r.value ρ) (B.value ρ) := by
  simp [block,SlotMath.blockSize]

theorem count_value (nw : Condition I) : (count nw r B).value ρ =
    SlotMath.count (decide (nw.holds ρ)) (r.value ρ) (B.value ρ) := by
  simp [count,SlotMath.count,SlotMath.slots]

@[simp] theorem side_value :
    (side r B i).value ρ = SlotMath.sideIndex (r.value ρ) (B.value ρ) (i.value ρ) := by
  simp [side,SlotMath.sideIndex]

theorem axis_value :
    (axis r B i).value ρ = (SlotMath.axis (r.value ρ) (B.value ρ) (i.value ρ)).val := by
  simp [axis,SlotMath.axis]

theorem coordinates_value (d : ℕ) :
    read ρ (coordinates r i d) =
      fun j => SlotMath.coordinate (r.value ρ) (i.value ρ) j.val := by
  funext j
  rw [XYZ.read,coordinates,eval_sub,Natural.read,Natural.value_mod,Natural.value_div,
    Natural.value_pow,Natural.value_mul,Natural.value_4,eval_mul,Expr.eval_2,Natural.read]
  rfl

theorem transverse_value :
    read ρ (transverse r B i) =
      SlotMath.transverse (r.value ρ) (B.value ρ) (i.value ρ) := by
  rw [transverse,coordinates_value,Natural.value_div,Natural.value_mod,side_value,
    block_value,offset_value]
  rfl

theorem two_value (u : Vec I) {a : Natural I} {j : Fin 3} (ha : a.value ρ = j.val)
    (v : Vec I 2) :
    Fraction.value ρ (Fraction.integer (squareTwo (out (omitAxis a u) v))) =
      transverseSq (read ρ u) j (read ρ v) := by
  have he (i : Fin 2) : eval ρ (omitAxis a u i) = read ρ u (j.succAbove i) :=
    congrFun (omit_value ρ ha u) i
  simp only [squareTwo,out,Fraction.value_integer,eval_add,eval_mul,he,Expr.eval_2,
    Int.cast_add,Int.cast_mul,Int.cast_ofNat,transverseSq,Fin.sum_univ_two,pow_two]
  rfl

theorem upper_value (u : Vec I) {a : Natural I} {j : Fin 3} (ha : a.value ρ = j.val)
    (v : Vec I 2) :
    (upper u B a v).value ρ = upperRoot (read ρ u) (B.value ρ) j (read ρ v) := by
  simp only [upper,Natural.value_sqrt,Natural.value_floor,Fraction.value_sub,Fraction.value_add,
    square_value,two_value ρ u ha v,upperRoot]

theorem half_value (x : Expr I) : eval ρ (half x) = eval ρ x / 2 := by
  rw [half,eval_floorDiv ρ (by rw [Expr.eval_2]; decide),Expr.eval_2]
  exact (floor_criterion _ _ _ (by decide)).mpr (by omega)

end SlotFields
end CoulombDynamics.Leaf
