module

public import CoulombDynamics.Leaf.Affine

/-!
# Physical families on any active group

These constructors instantiate all analytic and selector requirements
from physical parameters. Truncation, rounding and closure of addressed
partial permutations have already been proved for the actual tables.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

namespace Catalog

variable {V σ : Type*} {n m g q W f w J b : ℕ} {κ : ℝ}
  [Fintype σ] [DecidableEq σ] [DecidableEq V]
  (C : Catalog (Label n σ) V) (e : Fin W ↪ V) (p : Parameters) (S : Charges σ)
  (hm : 1 ≤ m) (hN : 1 ≤ recordCount n σ) (hW : f * W ≤ 8 * recordCount n σ)
  (hw : W ≤ w)

def bareFamily (hq : 1 ≤ q) (hκ : 0 ≤ κ) (hκ' : κ ≤ 32)
    (hr : unitError b ≤ p.side⁻¹) (T : ℝ) :
    Family (Config n m g) (GroupPaths w q (BarePaths m q)) (groupCost w q (bareCost m q))
      (2^b * maximalGap n m * groupCost w q (bareCost m q))
      T (C.generator e f (bareTerms p S κ)) := by
  have h := bareTerms_dense (n := n) (g := g) p S κ hq hN hm zero_lt_one T
  have ha := groupCost_pos (bareCost_pos m q) w q
  exact ⟨ha.le, mul_nonneg (by unfold maximalGap; positivity) ha.le,
    C.continuous e f h, C.skew e f h,
    C.bare_speed e p S hm hN hW hw hq hκ hκ' hr T,
    fun t _ => C.bare e p S hm hN hW hw hq κ t⟩

variable (hκ : 4 ≤ κ * p.side^2) (hq : 32 ≤ q) (hJ : 1 ≤ J)
  (hc : Covers (energy κ : Config n m g → ℝ) (chosenScale (recordCount n σ) m J q) J)

def rotationFamily :
    Family (Config n m g) (GroupPaths w q (Paths m J q)) (groupCost w q (2*q))
      ((q:ℝ)^2 * groupCost w q 1)
      1 (C.generator e f (rotationTerms p S κ (chosenScale (recordCount n σ) m J q) q)) := by
  have h := rotationTerms_dense p S hκ (chosenScale_ge hN hJ m q) hc hJ hN
    (by norm_num) (by norm_num) (chosenScale_condition _ _ _ _)
  exact ⟨(groupCost_pos (by positivity) _ _).le,
    mul_nonneg (_root_.sq_nonneg _) (groupCost_pos zero_lt_one _ _).le,
    C.continuous e f h, C.skew e f h,
    C.rotation_speed e p S hm hN hW hw hκ hq hJ hc,
    fun _ ht => C.rotation e p S hm hN hW hw hκ hq hJ hc ht⟩

def centralFamily (h₀ : 0 ≤ κ) (h₁ : κ ≤ 32) (T : ℝ) :
    Family (Config n m g) (GroupPaths w q (Paths m J q)) (groupCost w q (2*q))
      (maximalGap n m * groupCost w q (2*q))
      T (C.generator e f (centralTerms p S κ (chosenScale (recordCount n σ) m J q) q)) := by
  have h := centralTerms_dense p S hκ (chosenScale_ge hN hJ m q) hc hJ hN
    (by norm_num) (by norm_num) (chosenScale_condition _ _ _ _) T
  have ha := (groupCost_pos (by positivity : (0:ℝ) < 2*q) w q).le
  exact ⟨ha, mul_nonneg (by unfold maximalGap; positivity) ha,
    C.continuous e f h, C.skew e f h,
    C.central_speed e p S hm hN hW hw hκ hq hJ hc h₀ h₁ T,
    fun t _ => C.central e p S hm hN hW hw hκ hq hJ hc t⟩

end Catalog
end CoulombDynamics.Leaf
