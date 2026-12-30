module

public import CoulombDynamics.Fermion.Drive

/-!
# Balancing first- and second-order effects

The coefficient of the linear signal depends on the spin count. The
quadratic correction also depends on the uniform bound on total charge.
We choose one fixed interval constant before quantifying over instances.
-/

@[expose] public section

noncomputable section

open CoulombDynamics.Model (Parameters signal)

namespace CoulombDynamics.Fermion

variable {n m g d r C : ℕ} {p : Parameters} {h δ : ℝ}

def gain (g : ℕ) : ℝ := 1 / ((2 * (spacing g : ℝ))^6 * 4194304)

def loss (C : ℕ) : ℝ := 16 * (2 + (C : ℝ)) * 34

def fraction (g C : ℕ) : ℝ := min (1 / 1024) (gain g / (16 * loss C ^ 2))

theorem gain_pos (hg : 0 < g) : 0 < gain g := by
  have hs : 0 < spacing g := spacing_ge hg
  unfold gain
  positivity

theorem loss_pos (C : ℕ) : 0 < loss C := by unfold loss; positivity

theorem fraction_pos (hg : 0 < g) (C : ℕ) : 0 < fraction g C :=
  lt_min (by norm_num) (div_pos (gain_pos hg) (mul_pos (by norm_num) (pow_pos (loss_pos _) _)))

theorem fraction_small (g C : ℕ) : fraction g C ≤ 1 / 1024 := min_le_left _ _

theorem fraction_error (g C : ℕ) : 8 * loss C ^ 2 * fraction g C ≤ gain g / 2 := by
  have h₁ : fraction g C ≤ gain g / (16 * loss C ^ 2) := min_le_right _ _
  have h₂ := loss_pos C
  linarith [(le_div_iff₀ (by positivity : 0 < 16 * loss C ^ 2)).mp h₁]

theorem drive_nonneg (n W : ℕ) (p : Parameters) (hh : 0 ≤ h) :
    0 ≤ drive n W p h := by
  have := p.side_pos
  unfold drive
  positivity

theorem linear_gain (H : Sizes g n m d) (W : ℕ) (p : Parameters) (hh : 0 ≤ h) :
    gain g * drive n W p h ≤ h * (((d^3 : ℕ) : ℝ)^2 * ((W : ℝ) / p.side / 4194304)) := by
  have hs := p.side_pos
  have hg := gain_pos H.spin
  have hD : 0 < spacing g := spacing_ge H.spin
  rw [drive]
  calc
    _ ≤ gain g * (((2 * (spacing g : ℝ)) ^ 3 * ((d^3 : ℕ) : ℝ)) ^ 2 * h *
        (W / p.side)) := by
      gcongr
      exact H.count_lower
    _ = _ := by
      unfold gain
      field_simp

theorem scale_drive (p : Parameters) (n C W : ℕ) (h : ℝ) :
    2 * responseScale p n C W * h = 2 * loss C * drive n W p h := by
  unfold responseScale loss drive localScale
  ring

theorem quadratic_drive (p : Parameters) (C r : ℕ) (h : ℝ) (hn : 0 < n) :
    2 * quadraticError p n C (4*r) h =
      8 * loss C ^ 2 * ((n * h * r) / p.side) * drive n (4*r) p h := by
  rw [quadraticError_eq _ _ _ _ hn, loss, drive]
  push_cast
  ring

theorem Width.quadratic_le (L : Width n m d r p h (fraction g C))
    (H : Sizes g n m d) (hh : 0 ≤ h) :
    2 * quadraticError p n C (4*r) h ≤ gain g / 2 * drive n (4*r) p h := by
  rw [quadratic_drive _ _ _ _ H.positive]
  apply mul_le_mul_of_nonneg_right _ (drive_nonneg _ _ _ hh)
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ p.side_pos).mpr L.window)
    (by positivity : 0 ≤ 8 * loss C ^ 2)).trans (fraction_error g C)

theorem Width.mean_gain (L : Width n m d r p h (fraction g C)) (H : Sizes g n m d)
    (hh : 0 < h) :
    gain g * fraction g C * signal n (p.cutoff m) h ≤
      h * (((d^3 : ℕ) : ℝ)^2 * (((4*r : ℕ) : ℝ) / p.side / 4194304)) -
        2 * quadraticError p n C (4*r) h := by
  have h₁ := L.drive_ge H hh (fraction_pos H.spin C) (fraction_small _ _)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (gain_pos H.spin).le
  linarith [linear_gain H (4*r) p hh.le, L.quadratic_le H hh.le]

theorem Width.change_le (L : Width n m d r p h (fraction g C)) (H : Sizes g n m d)
    (hh : 0 < h) :
    2 * responseScale p n C (4*r) * h ≤
      2 * loss C * spacing g * signal n (p.cutoff m) h := by
  rw [scale_drive, mul_assoc (2 * loss C)]
  exact mul_le_mul_of_nonneg_left (L.drive_le H hh (fraction_small _ _))
    (mul_pos (by norm_num) (loss_pos _)).le

end CoulombDynamics.Fermion
