module

public import CoulombDynamics.Fermion.Width

/-!
# Comparison with the three regimes of the signal

Writing the common factor as `n² h W / side` isolates the effect of
rounding the width. Its ratio to the target signal stays between two
positive constants independent of time and cutoff.
-/

@[expose] public section

noncomputable section

open CoulombDynamics.Model (Parameters signal)

namespace CoulombDynamics.Fermion

variable {n m g d r : ℕ} {p : Parameters} {h δ : ℝ}

def drive (n W : ℕ) (p : Parameters) (h : ℝ) : ℝ :=
  (n : ℝ)^2 * h * (W / p.side)

theorem drive_window (n r : ℕ) (p : Parameters) (h : ℝ) :
    drive n (4*r) p h = (n / p.side) * (4 * (n * h * r)) := by
  unfold drive
  push_cast
  ring

theorem drive_space (n r : ℕ) (p : Parameters) (h : ℝ) :
    drive n (4*r) p h = (root n ^ 10 * h / p.side) * (4 * root n ^ 2 * r) := by
  rw [drive, ← root_six n]
  push_cast
  ring

theorem drive_speed (n r : ℕ) (p : Parameters) (hh : 0 < h) :
    drive n (4*r) p h = (root n ^ 11 * Real.sqrt h / p.side) *
      (4 * (root n * Real.sqrt h * r)) := by
  rw [drive, ← root_six n]
  push_cast
  linear_combination -4 * root n ^ 12 * r / p.side * Real.sq_sqrt hh.le

theorem Width.window_le (L : Width n m d r p h δ) :
    drive n (4*r) p h ≤ 4 * δ * n := by
  have hs := p.side_pos
  rw [drive_window]
  calc
    _ ≤ (n / p.side) * (4 * (δ * p.side)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left L.window (by norm_num))
        (by positivity)
    _ = _ := by field_simp

theorem Width.space_le (L : Width n m d r p h δ) (H : Sizes g n m d) :
    4 * root n ^ 2 * r ≤ (spacing g : ℝ) * m := by
  have h₁ : 8 * (d : ℝ) * r ≤ m := by
    refine le_trans ?_ L.space
    have hp : (1 : ℝ) ≤ pitch := by exact_mod_cast pitch_ge
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) hp) (by positivity)) (by positivity)
  calc
    _ ≤ 4 * (2 * (spacing g : ℝ) * d) * r := by gcongr; exact H.lower
    _ = (spacing g : ℝ) * (8 * d * r) := by ring
    _ ≤ _ := by gcongr

theorem Width.drive_le (L : Width n m d r p h δ) (H : Sizes g n m d)
    (hh : 0 < h) (hδ' : δ ≤ 1 / 1024) :
    drive n (4*r) p h ≤ (spacing g : ℝ) * signal n (p.cutoff m) h := by
  have hs := p.side_pos
  have hx := root_pos H.positive
  have hD : (1 : ℝ) ≤ spacing g := by exact_mod_cast spacing_ge H.spin
  have h₀ : 4 * δ ≤ (spacing g : ℝ) := by linarith
  rw [signal_root, mul_min_of_nonneg _ _ (Nat.cast_nonneg _),
    mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  refine le_min (L.window_le.trans (mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg _)))
    (le_min ?_ ?_)
  · rw [drive_space, Model.Parameters.cutoff]
    exact (mul_le_mul_of_nonneg_left (L.space_le H) (by positivity :
      0 ≤ root n ^ 10 * h / p.side)).trans_eq (by ring)
  rw [drive_speed n r p hh]
  have h₁ : 4 * (root n * Real.sqrt h * r) ≤ (spacing g : ℝ) * p.side := by
    linarith [L.speed, mul_le_mul_of_nonneg_right h₀ hs.le]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ root n ^ 11 * Real.sqrt h / p.side)).trans_eq (by field_simp)

theorem Width.drive_ge (L : Width n m d r p h δ) (H : Sizes g n m d)
    (hh : 0 < h) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 1024) :
    (2 * δ) * signal n (p.cutoff m) h ≤ drive n (4*r) p h := by
  have hs := p.side_pos
  have hx := root_pos H.positive
  have h₀ : 0 ≤ 2 * δ := by positivity
  rw [signal_root, mul_min_of_nonneg _ _ h₀, mul_min_of_nonneg _ _ h₀]
  rcases L.tight with h₁ | h₂ | h₃
  · refine (min_le_of_right_le (min_le_of_left_le ?_))
    have h₄ : (m : ℝ) ≤ 16 * root n ^ 2 * r := by
      exact h₁.trans (by linarith [mul_le_mul_of_nonneg_right H.upper (Nat.cast_nonneg r)])
    have h₅ : 2 * δ * (m : ℝ) ≤ 4 * root n ^ 2 * r := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * δ ≤ 1/4) (Nat.cast_nonneg m)]
    rw [drive_space, Model.Parameters.cutoff]
    exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left h₅
      (by positivity : 0 ≤ root n ^ 10 * h / p.side))
  · refine min_le_of_right_le (min_le_of_right_le ?_)
    have h₄ : 2 * δ * p.side ≤ 4 * (root n * Real.sqrt h * r) := by linarith
    rw [drive_speed n r p hh]
    exact Eq.trans_le (by field_simp) (mul_le_mul_of_nonneg_left h₄
      (by positivity : 0 ≤ root n ^ 11 * Real.sqrt h / p.side))
  refine min_le_of_left_le ?_
  have h₄ : 2 * δ * p.side ≤ 4 * (n * h * r) := by linarith
  rw [drive_window]
  exact Eq.trans_le (by field_simp) (mul_le_mul_of_nonneg_left h₄
    (by positivity : 0 ≤ n / p.side))

end CoulombDynamics.Fermion
