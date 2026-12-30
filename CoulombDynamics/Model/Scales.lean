module

public import CoulombDynamics.Model.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The two clocks and the size of the coherence signal -/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Model

def signal (n : ℕ) (Λ h : ℝ) : ℝ :=
  min (n : ℝ) (min ((n : ℝ) ^ (5/3 : ℝ) * h * Λ)
    ((n : ℝ) ^ (11/6 : ℝ) * Real.sqrt h))

def detection (n : ℕ) (Λ : ℝ) : ℝ :=
  max ((n : ℝ) ^ (-7/6 : ℝ) / Λ) ((n : ℝ) ^ (-8/3 : ℝ))

def algorithm (n : ℕ) (Λ : ℝ) : ℝ := 1 / ((n : ℝ) * min (n : ℝ) Λ)

theorem Parameters.cutoff_nonneg (p : Parameters) (m : ℕ) : 0 ≤ p.cutoff m :=
  div_nonneg (Nat.cast_nonneg _) p.side_pos.le

theorem Parameters.cutoff_pos (p : Parameters) {m : ℕ} (hm : 0 < m) : 0 < p.cutoff m :=
  div_pos (Nat.cast_pos.mpr hm) p.side_pos

theorem detection_pos {n : ℕ} (hn : 0 < n) (Λ : ℝ) : 0 < detection n Λ :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) (le_max_right _ _)

theorem algorithm_pos {n : ℕ} (hn : 0 < n) {Λ : ℝ} (hΛ : 0 < Λ) : 0 < algorithm n Λ :=
  one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (lt_min (Nat.cast_pos.mpr hn) hΛ))

end CoulombDynamics.Model
