module

public import CoulombDynamics.Leaf.Substitute

/-!
# Natural-number instructions for address arithmetic

Each instruction expands to signed integer expressions with a proved
nonnegative result. Subtraction truncates at zero and division is total.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Leaf.Expr

structure Natural (I : Type) where
  term : Expr I
  nonneg : ∀ r, 0 ≤ Expr.eval r term

namespace Natural

variable {I : Type}

def value (r : I → ℤ) (x : Natural I) : ℕ := (eval r x.term).toNat

@[simp] theorem read (r : I → ℤ) (x : Natural I) :
    eval r x.term = (x.value r : ℤ) := (Int.toNat_of_nonneg (x.nonneg r)).symm

def ofTerm (p : Expr I) : Natural I := ⟨pos p,by intro r; rw [eval_pos]; positivity⟩
def abs (p : Expr I) : Natural I := ⟨Expr.abs p,by intro r; rw [eval_abs]; exact abs_nonneg _⟩
def literal (a : ℕ) : Natural I := ⟨lit a,by intro; exact Int.natCast_nonneg _⟩
def add (x y : Natural I) : Natural I :=
  ⟨x.term+y.term,fun r => by rw [eval_add]; exact add_nonneg (x.nonneg _) (y.nonneg _)⟩
def mul (x y : Natural I) : Natural I :=
  ⟨x.term*y.term,fun r => by rw [eval_mul]; exact mul_nonneg (x.nonneg _) (y.nonneg _)⟩
def sub (x y : Natural I) := ofTerm (x.term-y.term)
def div (x y : Natural I) : Natural I :=
  ⟨quot x.term y.term,by intro r; rw [eval_quot]; positivity⟩
def mod (x y : Natural I) : Natural I :=
  ⟨rem x.term y.term,by intro r; rw [rem_nat r (read r x) (read r y)]; positivity⟩
def sqrt (x : Natural I) : Natural I :=
  ⟨root x.term,by intro r; rw [eval_root]; positivity⟩
def choose (c : Expr I) (x y : Natural I) : Natural I :=
  ⟨Expr.choose c x.term y.term,fun r => by
    rw [eval_choose]
    split
    · exact x.nonneg r
    · exact y.nonneg r⟩

instance : Add (Natural I) := ⟨add⟩
instance : Mul (Natural I) := ⟨mul⟩
instance : Sub (Natural I) := ⟨sub⟩
instance : Div (Natural I) := ⟨div⟩
instance : Mod (Natural I) := ⟨mod⟩
instance (n : ℕ) : OfNat (Natural I) n := ⟨literal n⟩

def power (x : Natural I) : ℕ → Natural I
  | 0 => 1
  | k+1 => power x k * x

instance : Pow (Natural I) ℕ := ⟨power⟩

variable (r : I → ℤ) (x y : Natural I)

@[simp] theorem value_ofTerm (p : Expr I) : value r (ofTerm p) = (eval r p).toNat := by
  simp only [value,ofTerm,eval_pos,Int.toNat_natCast]
@[simp] theorem value_abs (p : Expr I) : value r (abs p) = (eval r p).natAbs := by
  simp only [value,abs,eval_abs,← Int.natCast_natAbs,Int.toNat_natCast]
@[simp] theorem value_literal (n : ℕ) : value r (literal n) = n := by simp [value,literal]
@[simp] theorem value_ofNat (n : ℕ) : value r (OfNat.ofNat n) = n := value_literal _ _
@[simp] theorem value_add : value r (x+y) = value r x + value r y := by
  change (eval r (x.term+y.term)).toNat = _
  rw [eval_add,read,read,← Nat.cast_add,Int.toNat_natCast]
@[simp] theorem value_mul : value r (x*y) = value r x * value r y := by
  change (eval r (x.term*y.term)).toNat = _
  rw [eval_mul,read,read,← Nat.cast_mul,Int.toNat_natCast]
@[simp] theorem value_sub : value r (x-y) = value r x - value r y := by
  change value r (ofTerm (x.term-y.term)) = _
  rw [value_ofTerm,eval_sub,read,read]
  omega
@[simp] theorem value_div : value r (x/y) = value r x / value r y := by
  change (eval r (quot x.term y.term)).toNat = _
  rw [eval_quot,read,read,Int.natAbs_natCast,Int.natAbs_natCast,Int.toNat_natCast]
@[simp] theorem value_mod : value r (x%y) = value r x % value r y := by
  change (eval r (rem x.term y.term)).toNat = _
  rw [rem_nat r (read r x) (read r y),Int.toNat_natCast]
@[simp] theorem value_sqrt : value r x.sqrt = Nat.sqrt (value r x) := by
  change (eval r (root x.term)).toNat = _
  simp
@[simp] theorem value_choose (c : Expr I) :
    value r (choose c x y) = if 1 ≤ eval r c then value r x else value r y := by
  change (eval r (Expr.choose c x.term y.term)).toNat = _
  rw [eval_choose]
  split <;> rfl
@[simp] theorem value_pow (k : ℕ) : value r (x^k) = value r x ^ k := by
  induction k with
  | zero => exact (value_ofNat _ 1).trans (pow_zero _).symm
  | succ k ih =>
    change value r (x^k*x) = _
    rw [value_mul,ih,pow_succ]

def floor (x : Fraction I) := ofTerm x.floor

@[simp] theorem value_floor (p : Fraction I) :
    value r (floor p) = ⌊Fraction.value r p⌋₊ := by
  rw [floor,value_ofTerm,Fraction.eval_floor,Int.floor_toNat]

def fraction (x : Natural I) := Fraction.integer x.term

@[simp] theorem value_fraction : Fraction.value r x.fraction = value r x := by
  simp [fraction]

end Natural
end CoulombDynamics.Leaf
