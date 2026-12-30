module

public import CoulombDynamics.Leaf.Terms

/-!
# Signed floor division by a positive integer

The negative branch uses one less than the magnitude. It therefore
handles both exact multiples and nonzero remainders without a separate
divisibility test.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


namespace Expr

variable {I : Type} (r : I → ℤ)

def floorDiv (x y : Expr I) := branch x 0 (quot x y) (-(quot (-x-1) y) - 1)

theorem eval_quot_floor {x y : Expr I} (hx : 0 ≤ eval r x) (hy : 0 < eval r y) :
    eval r (quot x y) = ⌊(eval r x : ℝ) / eval r y⌋ := by
  have he (a : ℤ) (ha : 0 ≤ a) : (a.natAbs : ℝ) = a := by
    simp [abs_of_nonneg ha]
  rw [eval_quot, ← he _ hx, ← he _ hy.le, Int.floor_div_natCast, Int.floor_natCast]
  exact Int.ofNat_ediv_ofNat

theorem floor_criterion (x y z : ℤ) (hy : 0 < y) :
    ⌊(x:ℝ) / y⌋ = z ↔ z*y ≤ x ∧ x < (z+1)*y := by
  have hp : 0 < (y:ℝ) := by exact_mod_cast hy
  rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp]
  norm_cast

theorem eval_floorDiv {x y : Expr I} (hy : 0 < eval r y) :
    eval r (floorDiv x y) = ⌊(eval r x : ℝ) / eval r y⌋ := by
  change (if 0 ≤ eval r x then eval r (quot x y) else -eval r (quot (-x-1) y) + -1) = _
  split
  next hx => exact eval_quot_floor r hx hy
  next hx =>
    have hn : 0 ≤ eval r (-x-1) := by rw [eval_sub,eval_neg,eval_one]; omega
    have ht := (floor_criterion (eval r (-x-1)) (eval r y) _ hy).mp
      (eval_quot_floor r hn hy).symm
    rw [eval_sub,eval_neg,eval_one, add_mul,one_mul] at ht
    symm
    rw [floor_criterion _ _ _ hy]
    simp only [add_mul,neg_mul,one_mul]
    omega

theorem weight_floorDiv (x y : Expr I) :
    (floorDiv x y).weight ≤ 3*x.weight + 2*y.weight + 12 := by
  unfold floorDiv
  simp only [weight_branch,weight_sub,weight_neg,weight_quot,weight_zero,weight_one]
  omega

end Expr
end CoulombDynamics.Leaf
