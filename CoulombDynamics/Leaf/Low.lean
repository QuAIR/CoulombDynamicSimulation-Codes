module

public import CoulombDynamics.Leaf.High

/-!
# Exact selector without the rotating frame

The bare generator needs only one shell and one ordered edge. Its
common mass includes the shell count and the two endpoint registers,
while its dependence on the number of records cancels the outer clock.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

abbrev BarePaths (m q : ℕ) := Assignment (Position q) 1 × TransferCoins m

def bareCost (m q : ℕ) : ℝ :=
  8192 * shellCount (2*m) * (Fintype.card (Position q) : ℝ)^2

theorem bareCost_pos (m q : ℕ) : 0 < bareCost m q := by
  have hp := shellCount_pos (2*m)
  unfold bareCost
  positivity

variable {N n m g q : ℕ} {Λ : ℝ}

theorem bare_charge (hN : 1 ≤ N) (hΛ : 0 < Λ) :
    (bareDivisor N Λ)⁻¹ * (((Fintype.card (Position q) : ℝ)^2)^1 *
      (512 * shellCount (2*m) * Λ)) ≤ bareCost m q * reserve N := by
  unfold bareDivisor bareCost reserve
  have hn : (0:ℝ) < N := by positivity
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) (shellCount (2*m))]

variable {σ V : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq V]
  {pack : Label n σ → V} {s : Finset V}
  (p : Parameters) (S : Charges σ) (L : Lookup (Position q) pack s)
  (hm : 1 ≤ m) (hN : 1 ≤ recordCount n σ)

def bareBlock (κ t : ℝ) :
    Scaled (Config n m g) (BarePaths m q) (bareCost m q * supportCost (recordCount n σ) s.card)
      (cluster pack s (bareTerms p S κ) t) := by
  let D := bareDivisor (recordCount n σ) (p.cutoff m)
  let F : CollisionTable n m g σ 1 := oneCollision p S
  have he : normalized (kinetic (energy κ)) (contributions pack s F) D t =
      cluster pack s (bareTerms p S κ) t := by
    unfold contributions
    rw [normalized_sum]
    rfl
  by_cases hs : s.card ≤ 2
  · have hΛ : 0 < p.cutoff m := div_pos (Nat.cast_pos.mpr hm) p.side_pos
    have hD := bareDivisor_pos hN hΛ
    have h₀ := shellCount_pos (2*m)
    have hr : reserve (recordCount n σ) ≤ supportCost (recordCount n σ) s.card := by
      simpa only [pow_one] using degrees_le (s := s) (k := 1) hN (reserve_pos hN).le le_rfl hs
    let Z := (L.path (F := F) (fun w => bareCollision p S hm (w 0))).inPicture (energy κ) D t
    refine (Z.relax (by unfold D; positivity) ?_ (mul_pos (bareCost_pos _ _)
      (supportCost_pos hN s.card))).cast rfl he
    exact (bare_charge hN hΛ).trans (mul_le_mul_of_nonneg_left hr (bareCost_pos _ _).le)
  · have hz : contributions pack s F = 0 := by
      by_contra hn
      exact hs (contributions_small (oneCollision_law p S) hn)
    rw [hz, normalized_zero] at he
    exact (Scaled.zero _ _ _).cast rfl he

end CoulombDynamics.Leaf
