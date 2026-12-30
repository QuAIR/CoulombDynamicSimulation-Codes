module

public import CoulombDynamics.Model.Scales
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Detection and algorithmic spacing -/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Model

variable {n m g : ℕ} {Λ h c : ℝ}

theorem signal_iff (hn : 1 ≤ n) (hΛ : 0 < Λ) (hh : 0 ≤ h) :
    Real.sqrt n ≤ signal n Λ h ↔ detection n Λ ≤ h := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : 0 < (n : ℝ) := by positivity
  have h₀ : Real.sqrt n ≤ (n : ℝ) := (Real.sqrt_le_left hx.le).mpr (by nlinarith)
  have h₁ : Real.sqrt n ≤ (n:ℝ) ^ (5/3:ℝ) * h * Λ ↔
      (n:ℝ) ^ (-7/6:ℝ) / Λ ≤ h := by
    rw [div_le_iff₀ hΛ, mul_assoc, ← div_le_iff₀' (by positivity : 0 < (n:ℝ) ^ (5/3:ℝ)),
      Real.sqrt_eq_rpow, ← Real.rpow_sub hx]
    norm_num
  have h₂ : Real.sqrt n ≤ (n:ℝ) ^ (11/6:ℝ) * Real.sqrt h ↔
      (n:ℝ) ^ (-8/3:ℝ) ≤ h := by
    rw [← div_le_iff₀' (by positivity : 0 < (n:ℝ) ^ (11/6:ℝ)),
      Real.le_sqrt (by positivity) hh, Real.sqrt_eq_rpow, ← Real.rpow_sub hx,
      ← Real.rpow_mul_natCast hx.le]
    norm_num
  simp only [signal, detection, le_min_iff, max_le_iff, h₀, h₁, h₂, true_and]

theorem detection_le_algorithm (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    detection n Λ ≤ algorithm n Λ := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : 0 < (n : ℝ) := by positivity
  have hm := lt_min hx hΛ
  rw [detection, algorithm, max_le_iff]
  constructor
  · calc
      (n : ℝ)^(-7/6:ℝ) / Λ ≤ (n : ℝ)^(-1:ℝ) / Λ :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)) hΛ.le
      _ = 1/((n:ℝ)*Λ) := by rw [Real.rpow_neg_one]; field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hx.le)
  · calc
      (n:ℝ)^(-8/3:ℝ) ≤ (n : ℝ)^(-(2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
      _ = 1/((n:ℝ)*n) := by rw [Real.rpow_neg hx.le, Real.rpow_two, pow_two, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hx.le)

theorem algorithm_iff (hn : 0 < n) (hΛ : 0 < Λ) :
    h ≤ algorithm n Λ ↔ h * n * min (n:ℝ) Λ ≤ 1 := by
  have hd := lt_min (Nat.cast_pos.mpr hn) hΛ
  rw [algorithm, le_div_iff₀ (by positivity), mul_assoc]

/-- An explicit size beyond which both the electron count and the
coordinate cutoff exceed the chosen integer. -/
def packingSize (g r : ℕ) : ℕ := g * modes r + r + 1

theorem packing_large (r : ℕ) (hn : packingSize g r ≤ n) (hpack : 2*n ≤ g*modes m) :
    r < n ∧ r < m := by
  unfold packingSize at hn
  refine ⟨by omega, ?_⟩
  by_contra! h
  have hm : g*modes m ≤ g*modes r := by unfold modes; gcongr
  omega

theorem algorithm_fits (p : Parameters) (hc : 0 < c)
    (hn : packingSize g ⌈1/c⌉₊ ≤ n) (hpack : 2*n ≤ g*modes m) :
    algorithm n (p.cutoff m) ≤ c * p.side / n := by
  obtain ⟨hn',hm'⟩ := packing_large _ hn hpack
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hcn : 1/c ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn'.le)
  have hcm : 1/c ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm'.le)
  have hside := p.side_pos
  have hΛ := p.cutoff_pos (m:=m) (by omega)
  have hm : 1/c ≤ p.side * min (n:ℝ) (p.cutoff m) := by
    rw [mul_min_of_nonneg _ _ hside.le, le_min_iff, Parameters.cutoff, mul_div_cancel₀ _ hside.ne']
    exact ⟨hcn.trans (le_mul_of_one_le_left hnp.le p.side_ge),hcm⟩
  have hd := lt_min hnp hΛ
  rw [div_le_iff₀' hc] at hm
  rw [algorithm, div_le_div_iff₀ (by positivity) hnp]
  nlinarith only [mul_le_mul_of_nonneg_left hm hnp.le]

theorem matching_nonempty (p : Parameters) (hc : 0 < c)
    (hn : packingSize g ⌈1/c⌉₊ ≤ n) (hpack : 2*n ≤ g*modes m) :
    ∃ h, 0 < h ∧ h ≤ c * p.side / n ∧ detection n (p.cutoff m) ≤ h ∧
      h ≤ algorithm n (p.cutoff m) := by
  obtain ⟨hn',hm'⟩ := packing_large _ hn hpack
  have hΛ := p.cutoff_pos (m:=m) (by omega)
  exact ⟨_, algorithm_pos (n:=n) (by omega) hΛ, algorithm_fits p hc hn hpack,
    detection_le_algorithm (by omega) hΛ, le_rfl⟩

end CoulombDynamics.Returns
