module

public import CoulombDynamics.Leaf.Expression

/-!
# Derived terms for natural and signed arithmetic

Comparisons return integer zero or one. Positive divisors and nonnegative
operands recover the usual floor quotient and remainder.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


namespace Expr

variable {I : Type} (r : I → ℤ)

@[simp] theorem eval_var (i : I) : eval r (var i) = r i := rfl
@[simp] theorem eval_lit (x : ℤ) : eval r (lit x) = x := rfl
@[simp] theorem eval_numeral (n : ℕ) : eval r (OfNat.ofNat n) = n := rfl
@[simp] theorem eval_zero : eval r 0 = 0 := rfl
@[simp] theorem eval_one : eval r 1 = 1 := rfl
@[simp] theorem eval_neg (x : Expr I) : eval r (-x) = -eval r x := rfl
@[simp] theorem eval_add (x y : Expr I) : eval r (x+y) = eval r x + eval r y := rfl
@[simp] theorem eval_sub (x y : Expr I) : eval r (x-y) = eval r x - eval r y := by
  show eval r x + -eval r y = _
  rw [sub_eq_add_neg]
@[simp] theorem eval_mul (x y : Expr I) : eval r (x*y) = eval r x * eval r y := rfl
@[simp] theorem eval_root (x : Expr I) : eval r (root x) = Nat.sqrt (eval r x).natAbs := rfl
@[simp] theorem eval_quot (x y : Expr I) : eval r (quot x y) =
    (↑((eval r x).natAbs / (eval r y).natAbs : ℕ) : ℤ) := rfl
@[simp] theorem eval_branch (x y u v : Expr I) : eval r (branch x y u v) =
    if eval r y ≤ eval r x then eval r u else eval r v := rfl

@[simp] theorem weight_var (i : I) : (var i).weight = 1 := rfl
@[simp] theorem weight_lit (x : ℤ) : (lit (I:=I) x).weight = Nat.log 2 x.natAbs + 1 := rfl
@[simp] theorem weight_numeral (n : ℕ) :
    (OfNat.ofNat n : Expr I).weight = Nat.log 2 n + 1 := rfl
@[simp] theorem weight_zero : (0 : Expr I).weight = 1 := rfl
@[simp] theorem weight_one : (1 : Expr I).weight = 1 := rfl
@[simp] theorem weight_neg (x : Expr I) : (-x).weight = x.weight + 1 := rfl
@[simp] theorem weight_add (x y : Expr I) : (x+y).weight = x.weight + y.weight + 1 := rfl
@[simp] theorem weight_sub (x y : Expr I) : (x-y).weight = x.weight + y.weight + 2 := by
  change x.weight + (y.weight+1) + 1 = _
  omega
@[simp] theorem weight_mul (x y : Expr I) : (x*y).weight = x.weight + y.weight + 1 := rfl
@[simp] theorem weight_root (x : Expr I) : (root x).weight = x.weight + 1 := rfl
@[simp] theorem weight_quot (x y : Expr I) : (quot x y).weight = x.weight + y.weight + 1 := rfl
@[simp] theorem weight_branch (x y u v : Expr I) :
    (branch x y u v).weight = x.weight + y.weight + u.weight + v.weight + 1 := rfl

def ge (x y : Expr I) := branch x y 1 0
def lt (x y : Expr I) := branch x y 0 1
def equal (x y : Expr I) := branch x y (ge y x) 0
def choose (c x y : Expr I) := branch c 1 x y
def abs (x : Expr I) := quot x 1
def pos (x : Expr I) := branch x 0 x 0
def rem (x y : Expr I) := x - (quot x y)*y

@[simp] theorem eval_ge (x y : Expr I) :
    eval r (ge x y) = if eval r y ≤ eval r x then 1 else 0 := by simp [ge]
@[simp] theorem eval_lt (x y : Expr I) :
    eval r (lt x y) = if eval r x < eval r y then 1 else 0 := by
  simp only [lt,eval_branch,eval_zero,eval_one]
  split_ifs <;> omega
@[simp] theorem eval_equal (x y : Expr I) :
    eval r (equal x y) = if eval r x = eval r y then 1 else 0 := by
  simp only [equal,eval_branch,eval_ge,eval_zero]
  split_ifs <;> omega
@[simp] theorem eval_choose (c x y : Expr I) :
    eval r (choose c x y) = if 1 ≤ eval r c then eval r x else eval r y := rfl
@[simp] theorem eval_abs (x : Expr I) : eval r (abs x) = |eval r x| := by simp [abs]
@[simp] theorem eval_pos (x : Expr I) : eval r (pos x) = (eval r x).toNat := by
  change (if (0:ℤ) ≤ eval r x then eval r x else 0) = _
  split <;> omega

theorem rem_nat {x y : Expr I} {a b : ℕ} (hx : eval r x = a) (hy : eval r y = b) :
    eval r (rem x y) = (↑(a%b) : ℤ) := by
  simp only [rem, eval_sub, eval_mul, eval_quot, hx, hy, Int.natAbs_natCast]
  have he : a = a%b + (a/b)*b := by rw [Nat.mul_comm, Nat.mod_add_div]
  have hz := congrArg (fun z : ℕ => (z:ℤ)) he
  push_cast at hz
  omega

theorem lit_bound {x : ℤ} {k : ℕ} (h : x.natAbs ≤ 2^k) : (lit (I:=I) x).weight ≤ k+1 := by
  have hh := Nat.log_mono_right (b:=2) h
  rw [Nat.log_pow (by decide)] at hh
  exact Nat.add_le_add_right hh _

end Expr
end CoulombDynamics.Leaf
