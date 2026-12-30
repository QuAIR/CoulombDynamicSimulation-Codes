module

public import CoulombDynamics.Leaf.Floor

/-!
# Signed rational expressions with positive denominators

The operations retain unreduced integer pairs. Every denominator is
positive on every input, including failed addresses and an attempted
division by zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Leaf.Expr

structure Fraction (I : Type) where
  num : Expr I
  den : Expr I
  positive : ∀ r, 0 < Expr.eval r den

namespace Fraction

variable {I : Type}

def value (r : I → ℤ) (a : Fraction I) : ℝ := (eval r a.num : ℝ) / eval r a.den

def width (a : Fraction I) := a.num.weight + a.den.weight

def integer (x : Expr I) : Fraction I := ⟨x,1,by intro r; simp⟩

def make (x y : Expr I) : Fraction I :=
  ⟨x,branch y 1 y 1,by
    intro r
    change 0 < if 1 ≤ eval r y then eval r y else 1
    split <;> omega⟩

def add (a b : Fraction I) : Fraction I :=
  ⟨a.num*b.den+b.num*a.den,a.den*b.den,fun r => by
    rw [eval_mul]
    exact mul_pos (a.positive r) (b.positive r)⟩

def mul (a b : Fraction I) : Fraction I :=
  ⟨a.num*b.num,a.den*b.den,fun r => by
    rw [eval_mul]
    exact mul_pos (a.positive r) (b.positive r)⟩

def neg (a : Fraction I) : Fraction I := ⟨-a.num,a.den,a.positive⟩

def inv (a : Fraction I) : Fraction I :=
  make (branch a.num 1 a.den (branch (-a.num) 1 (-a.den) 0)) (Expr.abs a.num)

def select (p : Expr I) (a b : Fraction I) : Fraction I :=
  ⟨choose p a.num b.num,choose p a.den b.den,by
    intro r
    rw [eval_choose]
    split
    · exact a.positive r
    · exact b.positive r⟩

instance : Add (Fraction I) := ⟨add⟩
instance : Mul (Fraction I) := ⟨mul⟩
instance : Neg (Fraction I) := ⟨neg⟩
instance : Inv (Fraction I) := ⟨inv⟩
instance : Sub (Fraction I) := ⟨fun a b => a + -b⟩
instance : Div (Fraction I) := ⟨fun a b => a * b⁻¹⟩
instance (n : ℕ) : OfNat (Fraction I) n := ⟨integer (lit n)⟩

def floor (a : Fraction I) := floorDiv a.num a.den
def magnitude (a : Fraction I) : Fraction I := ⟨Expr.abs a.num,a.den,a.positive⟩
def ge (a b : Fraction I) := Expr.ge (a.num*b.den) (b.num*a.den)
def sign (a : Fraction I) := Expr.lt a.num 0

variable (r : I → ℤ) (a b : Fraction I)

theorem den_pos : (0:ℝ) < eval r a.den := by exact_mod_cast a.positive r

@[simp] theorem value_integer (x : Expr I) :
    value r (integer x) = eval r x := by simp [value,integer]

theorem value_make {x y : Expr I} (hy : 0 < eval r y) :
    value r (make x y) = (eval r x : ℝ) / eval r y := by
  change (eval r x : ℝ) / ↑(if 1 ≤ eval r y then eval r y else 1) = _
  rw [ite_eq_left (by omega : 1 ≤ eval r y)]

@[simp] theorem value_add : value r (a+b) = value r a + value r b := by
  change value r (add a b) = _
  simp only [value,add,eval_add,eval_mul,Int.cast_add,Int.cast_mul]
  rw [div_add_div _ _ (den_pos r a).ne' (den_pos r b).ne']
  ring

@[simp] theorem value_mul : value r (a*b) = value r a * value r b := by
  change value r (mul a b) = _
  simp only [value,mul,eval_mul,Int.cast_mul,div_mul_div_comm]

@[simp] theorem value_neg : value r (-a) = -value r a := by
  change value r (neg a) = _
  simp [value,neg,neg_div]

@[simp] theorem value_sub : value r (a-b) = value r a - value r b := by
  change value r (a + -b) = _
  rw [value_add,value_neg,sub_eq_add_neg]

@[simp] theorem value_inv : value r a⁻¹ = (value r a)⁻¹ := by
  change value r (inv a) = _
  by_cases h : eval r a.num = 0
  · simp [value,inv,make,h]
  have hx : 0 < eval r (Expr.abs a.num) := by rw [eval_abs]; exact abs_pos.mpr h
  rw [inv,value_make _ hx,eval_abs]
  change (↑(if 1 ≤ eval r a.num then eval r a.den else
    if 1 ≤ -eval r a.num then -eval r a.den else 0) : ℝ) / _ = _
  rw [value, inv_div]
  rcases lt_or_gt_of_ne h with ha | ha
  · rw [ite_eq_right (by omega : ¬ 1 ≤ eval r a.num),
      ite_eq_left (by omega : 1 ≤ -eval r a.num),abs_of_neg ha,Int.cast_neg,Int.cast_neg,
      neg_div_neg_eq]
  · rw [ite_eq_left (by omega : 1 ≤ eval r a.num), abs_of_pos ha]

@[simp] theorem value_div : value r (a/b) = value r a / value r b := by
  change value r (a*b⁻¹) = _
  rw [value_mul,value_inv,div_eq_mul_inv]

@[simp] theorem value_select (p : Expr I) :
    value r (select p a b) = if 1 ≤ eval r p then value r a else value r b := by
  simp only [select,value,eval_choose]
  split <;> rfl

@[simp] theorem value_zero : value r 0 = 0 := by
  change value r (integer (lit 0)) = _
  simp

@[simp] theorem value_one : value r 1 = 1 := by
  change value r (integer (lit 1)) = _
  simp

@[simp] theorem eval_floor : eval r a.floor = ⌊value r a⌋ :=
  eval_floorDiv r (a.positive r)

@[simp] theorem value_magnitude : value r a.magnitude = |value r a| := by
  simp only [magnitude,value,eval_abs,Int.cast_abs,abs_div,abs_of_pos (den_pos r a)]

@[simp] theorem eval_ge :
    eval r (ge a b) = if value r b ≤ value r a then 1 else 0 := by
  rw [ge,Expr.eval_ge]
  have he : value r b ≤ value r a ↔ eval r (b.num*a.den) ≤ eval r (a.num*b.den) := by
    rw [value,value,div_le_div_iff₀ (den_pos r b) (den_pos r a),eval_mul,eval_mul]
    norm_cast
  simp only [he]

@[simp] theorem eval_sign : eval r a.sign = if value r a < 0 then 1 else 0 := by
  have he : value r a < 0 ↔ eval r a.num < 0 := by
    rw [value,div_lt_iff₀ (den_pos r a),zero_mul]
    norm_cast
  simp only [sign,eval_lt,eval_zero,he]
  rfl

end Fraction
end CoulombDynamics.Leaf
