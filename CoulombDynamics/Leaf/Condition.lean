module

public import CoulombDynamics.Leaf.Natural

/-!
# Exact predicates for signed and rational instructions

The test wire is positive exactly when the predicate holds. The
conjunction and select instructions do not inspect real numbers.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Leaf.Expr

structure Condition (I : Type) where
  term : Expr I

namespace Condition

variable {I : Type}

def holds (r : I → ℤ) (x : Condition I) := 1 ≤ eval r x.term

instance (r : I → ℤ) (x : Condition I) : Decidable (holds r x) :=
  inferInstanceAs (Decidable (1 ≤ eval r x.term))

def literal (b : Bool) : Condition I := ⟨if b then 1 else 0⟩
def le (x y : Expr I) : Condition I := ⟨Expr.ge y x⟩
def lt (x y : Expr I) : Condition I := ⟨Expr.lt x y⟩
def eq (x y : Expr I) : Condition I := ⟨Expr.equal x y⟩
def leNat (x y : Natural I) := le x.term y.term
def ltNat (x y : Natural I) := lt x.term y.term
def eqNat (x y : Natural I) := eq x.term y.term
def leRat (x y : Fraction I) : Condition I := ⟨Fraction.ge y x⟩
def compl (x : Condition I) : Condition I := ⟨choose x.term 0 1⟩
def both (x y : Condition I) : Condition I := ⟨choose x.term y.term 0⟩
def implies (x y : Condition I) : Condition I := ⟨choose x.term y.term 1⟩

def int (x : Condition I) (a b : Expr I) := choose x.term a b
def nat (x : Condition I) (a b : Natural I) := Natural.choose x.term a b
def rat (x : Condition I) (a b : Fraction I) := Fraction.select x.term a b
def polar (x : Condition I) (a b : PolarExpr I) : PolarExpr I :=
  ⟨x.rat a.scale b.scale,x.rat a.radians b.radians,x.rat a.turns b.turns⟩

variable (r : I → ℤ)

@[simp] theorem holds_literal (b : Bool) : holds r (literal b) ↔ b := by
  cases b <;> simp [holds,literal]
@[simp] theorem holds_le (x y : Expr I) : holds r (le x y) ↔ eval r x ≤ eval r y := by
  simp only [holds,le,eval_ge]
  split <;> omega
@[simp] theorem holds_lt (x y : Expr I) : holds r (lt x y) ↔ eval r x < eval r y := by
  simp only [holds,lt,eval_lt]
  split <;> omega
@[simp] theorem holds_eq (x y : Expr I) : holds r (eq x y) ↔ eval r x = eval r y := by
  simp only [holds,eq,eval_equal]
  split <;> omega
@[simp] theorem holds_leNat (x y : Natural I) :
    holds r (leNat x y) ↔ x.value r ≤ y.value r := by simp [leNat]
@[simp] theorem holds_ltNat (x y : Natural I) :
    holds r (ltNat x y) ↔ x.value r < y.value r := by simp [ltNat]
@[simp] theorem holds_eqNat (x y : Natural I) :
    holds r (eqNat x y) ↔ x.value r = y.value r := by simp [eqNat]
@[simp] theorem holds_leRat (x y : Fraction I) :
    holds r (leRat x y) ↔ x.value r ≤ y.value r := by
  simp only [holds,leRat,Fraction.eval_ge]
  split <;> simp_all

variable (x y : Condition I)

@[simp] theorem holds_compl : holds r x.compl ↔ ¬holds r x := by
  simp only [holds,compl,eval_choose,eval_zero,eval_one]
  split <;> omega
@[simp] theorem holds_both : holds r (x.both y) ↔ holds r x ∧ holds r y := by
  simp only [holds,both,eval_choose,eval_zero]
  split <;> omega
@[simp] theorem holds_implies : holds r (x.implies y) ↔ (holds r x → holds r y) := by
  simp only [holds,implies,eval_choose,eval_one]
  split <;> omega

@[simp] theorem eval_int (a b : Expr I) :
    eval r (x.int a b) = if holds r x then eval r a else eval r b := rfl
@[simp] theorem value_nat (a b : Natural I) :
    Natural.value r (x.nat a b) = if holds r x then a.value r else b.value r :=
  Natural.value_choose r a b x.term
@[simp] theorem value_rat (a b : Fraction I) :
    Fraction.value r (x.rat a b) = if holds r x then a.value r else b.value r :=
  Fraction.value_select r a b x.term
@[simp] theorem read_polar (a b : PolarExpr I) :
    PolarExpr.read r (x.polar a b) = if holds r x then a.read r else b.read r := by
  simp only [PolarExpr.read,polar,value_rat]
  split <;> rfl

end Condition
end CoulombDynamics.Leaf
