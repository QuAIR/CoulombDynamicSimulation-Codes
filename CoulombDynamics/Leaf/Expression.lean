module

public import CoulombDynamics.Leaf.Arithmetic

/-!
# Integer expression trees and overflow bounds

The weight charges the bit length of literals and one unit per operation
and variable. Every intermediate has a magnitude bounded by this weight
times the input word length in the exponent.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace

inductive Expr (I : Type)
  | var (i : I)
  | lit (z : ℤ)
  | neg (x : Expr I)
  | root (x : Expr I)
  | add (x y : Expr I)
  | mul (x y : Expr I)
  | quot (x y : Expr I)
  | branch (x y u v : Expr I)

namespace Expr

variable {I : Type} {k : ℕ}

instance : Add (Expr I) := ⟨add⟩
instance : Mul (Expr I) := ⟨mul⟩
instance : Neg (Expr I) := ⟨neg⟩
instance : Sub (Expr I) := ⟨fun x y => x + -y⟩
instance (n : ℕ) : OfNat (Expr I) n := ⟨lit n⟩

def eval (r : I → ℤ) : Expr I → ℤ
  | .var i => r i
  | .lit z => z
  | .neg x => -eval r x
  | .root x => Nat.sqrt (eval r x).natAbs
  | .add x y => eval r x + eval r y
  | .mul x y => eval r x * eval r y
  | .quot x y => ((eval r x).natAbs / (eval r y).natAbs : ℕ)
  | .branch x y u v => if eval r y ≤ eval r x then eval r u else eval r v

def weight : Expr I → ℕ
  | .var _ => 1
  | .lit z => Nat.log 2 z.natAbs + 1
  | .neg x | .root x => weight x + 1
  | .add x y | .mul x y | .quot x y => weight x + weight y + 1
  | .branch x y u v => weight x + weight y + weight u + weight v + 1

theorem weight_pos (x : Expr I) : 0 < x.weight := by
  cases x <;> simp [weight]

def Small (k : ℕ) (r : I → ℤ) := ∀ i, (r i).natAbs ≤ 2^k

theorem height_mono {x y : ℕ} (h : x ≤ y) :
    (2:ℕ)^((k+1)*x) ≤ 2^((k+1)*y) :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

theorem height_sum {x y : ℕ} :
    (2:ℕ)^((k+1)*x) + 2^((k+1)*y) ≤ 2^((k+1)*(x+y+1)) := by
  let m := 2^((k+1)*(x+y))
  calc
    _ ≤ m+m := Nat.add_le_add (height_mono (by omega)) (height_mono (by omega))
    _ = m*2 := (Nat.mul_two _).symm
    _ ≤ _ := by rw [Nat.mul_add (k+1) (x+y), pow_add, Nat.mul_one]
                exact Nat.mul_le_mul_left _ (Nat.one_lt_two_pow (by omega))

theorem height {r : I → ℤ} (h : Small k r) (e : Expr I) :
    (eval r e).natAbs ≤ 2^((k+1)*e.weight) := by
  induction e with
  | var i =>
    rw [eval, weight, Nat.mul_one]
    exact (h i).trans (Nat.pow_le_pow_right (by decide) (by omega))
  | lit z =>
    rw [eval, weight]
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) z.natAbs).le.trans
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
  | neg x ih =>
    rw [eval, Int.natAbs_neg, weight]
    exact ih.trans (height_mono (by omega))
  | root x ih =>
    rw [eval, Int.natAbs_natCast, weight]
    exact (Nat.sqrt_le_self _).trans (ih.trans (height_mono (by omega)))
  | add x y ihx ihy =>
    rw [eval, weight]
    exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add ihx ihy).trans height_sum)
  | mul x y ihx ihy =>
    rw [eval, Int.natAbs_mul, weight]
    apply (Nat.mul_le_mul ihx ihy).trans
    rw [← pow_add, ← Nat.mul_add]
    exact height_mono (by omega)
  | quot x y ihx ihy =>
    rw [eval, Int.natAbs_natCast, weight]
    exact (Nat.div_le_self _ _).trans (ihx.trans (height_mono (by omega)))
  | branch x y u v ihx ihy ihu ihv =>
    rw [eval, weight]
    split
    · exact ihu.trans (height_mono (by omega))
    · exact ihv.trans (height_mono (by omega))

theorem fits {r : I → ℤ} (h : Small k r) (e : Expr I) {w : ℕ}
    (hw : (k+1)*e.weight < w) : (eval r e).natAbs < 2^w :=
  (height h e).trans_lt (Nat.pow_lt_pow_right (by decide) hw)

end Expr
end CoulombDynamics.Leaf
