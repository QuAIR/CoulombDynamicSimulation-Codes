module

public import CoulombDynamics.Leaf.Inheritance

/-!
# Explicit speeds for all three inherited clocks

The high-cutoff picture uses a divisor at least one. In the bare
picture the reciprocal box length is bounded below by one grid unit
whenever the rounded model has not vanished.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

variable {V σ : Type*} {n m g q J W f w b : ℕ} {κ T : ℝ}

def maximalGap (n m : ℕ) : ℝ := 96 * n * (m:ℝ)^2

theorem gap_le (hκ : 0 ≤ κ) (hκ' : κ ≤ 32) (x y : Config n m g) :
    |energy κ x - energy κ y| ≤ maximalGap n m := by
  apply (energy_gap_bound hκ x y).trans
  unfold maximalGap
  apply (mul_le_mul_of_nonneg_right hκ' (by positivity : 0 ≤ n * (3 * (m:ℝ)^2))).trans_eq
  ring

theorem sample_lower {x : ℝ} (r : DyadicSample b x) (h : 0 < r.down) :
    unitError b ≤ r.down := by
  rw [r.down_code, gridValue] at h ⊢
  have hp : 0 < ((max 0 (r.code-1) : ℤ) : ℝ) :=
    (div_pos_iff_of_pos_right (by positivity)).mp h
  have hh : (0:ℤ) < max 0 (r.code-1) := by exact_mod_cast hp
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ max 0 (r.code-1) by omega))
    (by positivity)

theorem bare_inverse (p : Parameters) (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N)
    (hr : unitError b ≤ p.side⁻¹) : |(bareDivisor N (p.cutoff m))⁻¹| ≤ 2^b := by
  have hΛ : 0 < p.cutoff m := div_pos (Nat.cast_pos.mpr hm) p.side_pos
  have hD := bareDivisor_pos hN hΛ
  rw [abs_of_pos (inv_pos.mpr hD), inv_le_comm₀ hD (by positivity), ← one_div]
  apply hr.trans
  unfold bareDivisor
  apply le_trans _ (le_mul_of_one_le_left hΛ.le (by
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith))
  change p.side⁻¹ ≤ (m:ℝ)/p.side
  rw [div_eq_mul_inv]
  exact le_mul_of_one_le_left (inv_nonneg.mpr p.side_pos.le) (by exact_mod_cast hm)

namespace Catalog

variable [Fintype σ] [DecidableEq σ] [DecidableEq V]
  (C : Catalog (Label n σ) V) (e : Fin W ↪ V) (p : Parameters) (S : Charges σ)
  (hm : 1 ≤ m) (hN : 1 ≤ recordCount n σ) (hW : f * W ≤ 8 * recordCount n σ)
  (hw : W ≤ w)

include hm hN hW hw in
theorem bare_speed (hq : 1 ≤ q) (hκ : 0 ≤ κ) (hκ' : κ ≤ 32)
    (hr : unitError b ≤ p.side⁻¹) (T : ℝ) :
    Grid.Speed (C.generator (m := m) (g := g) e f (bareTerms p S κ)) T
      (2^b * maximalGap n m * groupCost w q (bareCost m q)) := by
  have hp := C.pictured (g := g) (m := m) (F := bareTerms p S κ) e f (energy κ)
    (d := bareDivisor (recordCount n σ) (p.cutoff m))
    (fun r => pictured_normalized _ _ _)
  have h₀ := (C.bare (g := g) e p S hm hN hW hw hq κ 0).entries
    (groupCost_pos (bareCost_pos _ _) _ _).le
  apply hp.speed h₀ _ (by unfold maximalGap; positivity)
  exact fun x y => mul_le_mul (bare_inverse p hm hN hr) (gap_le hκ hκ' x y)
    (abs_nonneg _) (by positivity)

variable (hκ : 4 ≤ κ * p.side^2) (hq : 32 ≤ q) (hJ : 1 ≤ J)
  (hc : Covers (energy κ : Config n m g → ℝ) (chosenScale (recordCount n σ) m J q) J)

include hm hN hW hw hκ hq hJ hc in
theorem central_speed (h₀ : 0 ≤ κ) (h₁ : κ ≤ 32) (T : ℝ) :
    Grid.Speed (C.generator (m := m) (g := g) e f
      (centralTerms p S κ (chosenScale (recordCount n σ) m J q) q)) T
      (maximalGap n m * groupCost w q (2*q)) := by
  let D := chosenScale (recordCount n σ) m J q
  have hD : 1 ≤ D := chosenScale_ge hN hJ m q
  have hp := C.pictured (g := g) (m := m) (F := centralTerms p S κ D q) e f (energy κ)
    (d := D^2) (fun r => pictured_normalized _ _ _)
  have hb := (C.central e p S hm hN hW hw hκ hq hJ hc 0).entries
    (groupCost_pos (by positivity) _ _).le
  apply hp.speed hb _ (by unfold maximalGap; positivity)
  intro i j
  have hle : |(D^2)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hD)
  exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans (gap_le h₀ h₁ i j)

end Catalog
end CoulombDynamics.Leaf
