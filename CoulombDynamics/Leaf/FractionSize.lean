module

public import CoulombDynamics.Leaf.Fraction

/-!
# Expression weights of rational operations

Products concatenate the integer factors in each component. In
particular, a growing denominator is used only once per product.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Leaf.Expr

namespace Fraction

variable {I : Type} (a b : Fraction I)

@[simp] theorem width_integer (x : Expr I) : (integer x).width = x.weight + 1 := rfl

@[simp] theorem width_zero : (0 : Fraction I).width = 2 := rfl
@[simp] theorem width_one : (1 : Fraction I).width = 2 := rfl

theorem num_le : a.num.weight ≤ a.width := Nat.le_add_right _ _
theorem den_le : a.den.weight ≤ a.width := Nat.le_add_left _ _

@[simp] theorem width_make (x y : Expr I) :
    (make x y).width = x.weight + (2*y.weight + 3) := by
  simp only [width,make,weight_branch,weight_one]
  omega

@[simp] theorem width_mul : (a*b).width = a.width+b.width+2 := by
  change (mul a b).width = _
  simp only [width,mul,weight_mul]
  omega

@[simp] theorem width_neg : (-a).width = a.width+1 := by
  change (neg a).width = _
  simp only [width,neg,weight_neg]
  omega

@[simp] theorem width_select (p : Expr I) :
    (select p a b).width = 2*p.weight + a.width+b.width+4 := by
  simp only [select,width,choose,weight_branch,weight_one]
  omega

@[simp] theorem width_magnitude : a.magnitude.width = a.width+2 := by
  simp only [width,magnitude,Expr.abs,weight_quot,weight_one]
  omega

theorem width_add : (a+b).width ≤ 2*(a.width+b.width)+4 := by
  change (add a b).width ≤ _
  simp only [width,add,weight_add,weight_mul]
  omega

theorem width_sub : (a-b).width ≤ 2*(a.width+b.width)+6 := by
  apply (width_add a (-b)).trans
  rw [width_neg]
  omega

theorem width_inv : (a⁻¹).width ≤ 4*a.width+16 := by
  change (inv a).width ≤ _
  unfold inv
  rw [width_make]
  simp only [Expr.abs,weight_branch,weight_one,weight_zero,weight_neg,weight_quot,width]
  omega

theorem width_div : (a/b).width ≤ a.width+4*b.width+18 := by
  change (a*b⁻¹).width ≤ _
  rw [width_mul]
  have h := b.width_inv
  omega

theorem weight_floor : a.floor.weight ≤ 3*a.width + 12 :=
  (weight_floorDiv _ _).trans (by unfold width; omega)

@[simp] theorem weight_ge :
    (ge a b).weight = a.width+b.width+5 := by
  simp only [ge,Expr.ge,weight_branch,weight_mul,weight_zero,weight_one,width]
  omega

theorem weight_sign : a.sign.weight ≤ a.width+4 := by
  simp only [sign,Expr.lt,weight_branch,weight_zero,weight_one,width]
  omega

end Fraction
end CoulombDynamics.Leaf
