module

public import CoulombDynamics.Leaf.ScalarFormula

/-!
# Natural-number formulas for static address data

Each division and remainder is total, including on a zero divisor.
Literal costs are logarithmic in their values. Powers use a fixed
number of factors determined by the compile-time order.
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

namespace NatField

def constant (E : X → I → ℤ) (j : ℕ) :
    NatField E (Nat.log 2 j + 1) (fun _ => j) :=
  ⟨Natural.literal j,by simp [Natural.literal],fun _ => Natural.value_literal _ _⟩

def small (E : X → I → ℤ) (j : ℕ) (hj : j ≤ a) : NatField E (a+1) (fun _ => j) :=
  (constant E j).mono (Nat.succ_le_succ ((Nat.log_le_self 2 j).trans hj))

def bounded (E : X → I → ℤ) (j : ℕ) (hj : j ≤ 2^a) : NatField E (a+1) (fun _ => j) :=
  (constant E j).mono (Nat.succ_le_succ
    ((Nat.log_mono_right hj).trans_eq (Nat.log_pow (by decide) _)))

def add (h : NatField E a f) (j : NatField E b g) :
    NatField E (a+b+1) (fun x => f x + g x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,j⟩ := j
  exact ⟨t+r,Nat.succ_le_succ (Nat.add_le_add ht hr),fun x => by simp [h,j]⟩

def mul (h : NatField E a f) (j : NatField E b g) :
    NatField E (a+b+1) (fun x => f x * g x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,j⟩ := j
  exact ⟨t*r,Nat.succ_le_succ (Nat.add_le_add ht hr),fun x => by simp [h,j]⟩

def div (h : NatField E a f) (j : NatField E b g) :
    NatField E (a+b+1) (fun x => f x / g x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,j⟩ := j
  exact ⟨t/r,Nat.succ_le_succ (Nat.add_le_add ht hr),fun x => by simp [h,j]⟩

def mod (h : NatField E a f) (j : NatField E b g) :
    NatField E (2*a+2*b+4) (fun x => f x % g x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,j⟩ := j
  refine ⟨t%r,?_,fun x => by simp [h,j]⟩
  change (Natural.mod t r).term.weight ≤ _
  simp only [Natural.mod,rem,weight_sub,weight_mul,weight_quot]
  omega

def sub (h : NatField E a f) (j : NatField E b g) :
    NatField E (2*a+2*b+7) (fun x => f x - g x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,j⟩ := j
  refine ⟨t-r,?_,fun x => by simp [h,j]⟩
  change (Natural.sub t r).term.weight ≤ _
  simp only [Natural.sub,Natural.ofTerm,pos,weight_sub,weight_branch,Expr.weight_zero]
  omega

def pow (h : NatField E a f) (k : ℕ) :
    NatField E (1+k*(a+1)) (fun x => f x^k) := by
  induction k with
  | zero => simpa using constant E 1
  | succ k ih =>
    simp only [pow_succ,Nat.succ_mul]
    exact (ih.mul h).mono (by omega)

def eq (h : NatField E a f) (j : NatField E b g) :
    Flag E (2*a+2*b+5) (fun x => f x = g x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,j⟩ := j
  refine ⟨Condition.eqNat t r,?_,fun x => by simp [h,j]⟩
  simp only [Condition.eqNat,Condition.eq,equal,Expr.ge,weight_branch,weight_one,Expr.weight_zero]
  omega

def lt (h : NatField E a f) (j : NatField E b g) :
    Flag E (a+b+3) (fun x => f x < g x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,j⟩ := j
  refine ⟨Condition.ltNat t r,?_,fun x => by simp [h,j]⟩
  simp only [Condition.ltNat,Condition.lt,Expr.lt,weight_branch,weight_one,Expr.weight_zero]
  omega

def le (h : NatField E a f) (j : NatField E b g) :
    Flag E (a+b+3) (fun x => f x ≤ g x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,j⟩ := j
  refine ⟨Condition.leNat t r,?_,fun x => by simp [h,j]⟩
  simp only [Condition.leNat,Condition.le,Expr.ge,weight_branch,weight_one,Expr.weight_zero]
  omega

def choose (h : Flag E d A) (j : NatField E a f) (k : NatField E b g) :
    NatField E (d+a+b+2) (fun x => if A x then f x else g x) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨t,ht,j⟩ := j
  obtain ⟨r,hr,k⟩ := k
  refine ⟨c.nat t r,?_,fun x => by simp [h,j,k]⟩
  simp only [Condition.nat,Natural.choose,Expr.choose,weight_branch,weight_one]
  omega

end NatField
end Formula
end CoulombDynamics.Leaf
