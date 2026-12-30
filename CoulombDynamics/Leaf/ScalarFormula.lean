module

public import CoulombDynamics.Leaf.Formula

/-!
# Static rational arithmetic

Products and powers retain unreduced integer pairs. The denominator
may be shared symbolically only through its explicit expression
weight, which grows linearly in a fixed exponent.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr
namespace Formula

variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d : ℕ}
  {f g : X → ℕ} {u v : X → ℝ} {p : X → Polar} {A B : X → Prop}

namespace Scalar

def zero (E : X → I → ℤ) : Scalar E 2 (fun _ => 0) :=
  ⟨0,le_rfl,fun _ => Fraction.value_zero _⟩

def one (E : X → I → ℤ) : Scalar E 2 (fun _ => 1) :=
  ⟨1,le_rfl,fun _ => Fraction.value_one _⟩

def two (E : X → I → ℤ) : Scalar E 3 (fun _ => 2) := by
  exact ⟨Fraction.integer (.lit 2),le_rfl,fun _ => by simp⟩

def neg (h : Scalar E a u) : Scalar E (a+1) (fun x => -u x) := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨-t,by rw [Fraction.width_neg]; omega,fun x => by simp [h]⟩

def inv (h : Scalar E a u) : Scalar E (4*a+16) (fun x => (u x)⁻¹) := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t⁻¹,t.width_inv.trans (by omega),fun x => by simp [h]⟩

def mul (h : Scalar E a u) (g : Scalar E b v) : Scalar E (a+b+2) (fun x => u x*v x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,g⟩ := g
  exact ⟨t*r,by rw [Fraction.width_mul]; omega,fun x => by simp [h,g]⟩

def add (h : Scalar E a u) (g : Scalar E b v) : Scalar E (2*(a+b)+4) (fun x => u x+v x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,g⟩ := g
  exact ⟨t+r,(t.width_add r).trans (by omega),fun x => by simp [h,g]⟩

def div (h : Scalar E a u) (g : Scalar E b v) :
    Scalar E (a+4*b+18) (fun x => u x/v x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,g⟩ := g
  exact ⟨t/r,(t.width_div r).trans (by omega),fun x => by simp [h,g]⟩

def pow (h : Scalar E a u) (n : ℕ) : Scalar E (2+n*(a+2)) (fun x => u x^n) := by
  induction n with
  | zero => simpa using one E
  | succ n ih =>
    simp only [pow_succ,Nat.succ_mul]
    exact (ih.mul h).mono (by omega)

def choose (f : Flag E d A) (h : Scalar E a u) (g : Scalar E b v) :
    Scalar E (2*d+a+b+4) (fun x => if A x then u x else v x) := by
  obtain ⟨c,hc,f⟩ := f
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,g⟩ := g
  refine ⟨c.rat t r,?_,fun x => by simp [h,g,f]⟩
  rw [Condition.rat,Fraction.width_select]
  omega

end Scalar

def NatField.scalar (h : NatField E a f) : Scalar E (a+1) (fun x => (f x:ℝ)) := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t.fraction,by rw [Natural.fraction,Fraction.width_integer]; omega,
    fun x => by simp [h]⟩

end Formula
end CoulombDynamics.Leaf
