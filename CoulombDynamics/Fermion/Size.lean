module

public import CoulombDynamics.Fermion.Average
public import CoulombDynamics.Model.Scales

/-!
# Choosing the number of active packets

A sixth root makes the two nontrivial powers in the signal into integer
powers. The density loss in the packing depends only on the spin count.
-/

@[expose] public section

noncomputable section

open CoulombDynamics.Model (modes signal)

namespace CoulombDynamics.Fermion

variable {n m g d : ℕ}

def root (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 6 : ℝ)

theorem root_pos (hn : 0 < n) : 0 < root n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

theorem root_six (n : ℕ) : root n ^ 6 = n := by
  rw [root, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem root_squared_cube (n : ℕ) : (root n ^ 2) ^ 3 = n := by
  rw [← pow_mul]
  exact root_six n

theorem root_squared_le (hn : 0 < n) : root n ^ 2 ≤ n := by
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.cast_nonneg _)
  rw [root_squared_cube]
  exact le_self_pow₀ (by exact_mod_cast hn) (by decide)

theorem signal_root (n : ℕ) (Λ h : ℝ) :
    signal n Λ h = min (n : ℝ) (min (root n ^ 10 * h * Λ) (root n ^ 11 * Real.sqrt h)) := by
  rw [signal, root, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem pitch_ge : 1 ≤ pitch := by unfold pitch; decide

def spacing (g : ℕ) : ℕ := 48 * pitch * g

theorem spacing_pitch (hg : 0 < g) : pitch ≤ spacing g := by
  unfold spacing
  exact le_trans (by omega : pitch ≤ 48 * pitch) (Nat.le_mul_of_pos_right _ hg)

theorem spacing_ge (hg : 0 < g) : 1 ≤ spacing g := pitch_ge.trans (spacing_pitch hg)

theorem floor_bounds {x : ℝ} (hx : 2 ≤ x) :
    2 ≤ ⌊x⌋₊ ∧ (⌊x⌋₊ : ℝ) ≤ x ∧ x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  refine ⟨Nat.le_floor (by norm_num; exact hx), Nat.floor_le (by linarith), ?_⟩
  linarith [Nat.lt_floor_add_one x]

theorem cutoff_room (hg : 0 < g) (hm : 1 ≤ m) (hcap : 2*n ≤ g * modes m)
    (hd : (spacing g * d)^3 ≤ n) : 16 * pitch * d ≤ m := by
  have hg₁ := le_self_pow₀ (show 1 ≤ g from hg) (by decide : 3 ≠ 0)
  have h : spacing g * d ≤ g * (3*m) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _)
    rw [mul_pow g]
    exact hd.trans (le_trans (by omega : n ≤ g * modes m)
      (Nat.mul_le_mul hg₁ (Nat.pow_le_pow_left (show 2*m+1 ≤ 3*m by omega) 3)))
  have he : (16 * pitch * d) * (3*g) ≤ m * (3*g) := by
    unfold spacing at h
    convert h using 1 <;> ring
  exact Nat.le_of_mul_le_mul_right he (by positivity)

/-- Size and packing inequalities for the grid used in a witness. -/
structure Sizes (g n m d : ℕ) : Prop where
  spin : 0 < g
  positive : 0 < n
  two : 2 ≤ d
  capacity : 2*n ≤ g * modes m
  room : 16 * pitch * d ≤ m
  count : d^3 ≤ n
  upper : (pitch : ℝ) * d ≤ root n ^ 2
  lower : root n ^ 2 ≤ 2 * (spacing g : ℝ) * d

theorem sizes_exist (hg : 0 < g) (hn : (2 * spacing g)^3 ≤ n)
    (hm : 1 ≤ m) (hcap : 2*n ≤ g * modes m) : ∃ d, Sizes g n m d := by
  have hs : 0 < spacing g := spacing_ge hg
  have hs' : (0 : ℝ) < spacing g := Nat.cast_pos.mpr hs
  have h₁ : 2 * (spacing g : ℝ) ≤ root n ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (sq_nonneg _)
    rw [root_squared_cube]
    exact_mod_cast hn
  let d := ⌊root n ^ 2 / spacing g⌋₊
  obtain ⟨ht,hu,hl⟩ := floor_bounds ((le_div_iff₀ hs').mpr h₁)
  have he : (spacing g : ℝ) * d ≤ root n ^ 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hs').mp hu
  have hd : (spacing g * d)^3 ≤ n := by
    have h := pow_le_pow_left₀ (by positivity) he 3
    rw [root_squared_cube] at h
    exact_mod_cast h
  refine ⟨d, hg, lt_of_lt_of_le (by positivity) hn, ht, hcap, cutoff_room hg hm hcap hd,
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hs) _).trans hd, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (spacing_pitch hg))
      (Nat.cast_nonneg d)).trans he
  have hl' : root n ^ 2 ≤ 2 * (d : ℝ) * spacing g := (div_le_iff₀ hs').mp hl
  rwa [mul_right_comm]

theorem Sizes.count_lower (H : Sizes g n m d) :
    (n : ℝ) ≤ (2 * (spacing g : ℝ)) ^ 3 * ((d^3 : ℕ) : ℝ) := by
  have h := pow_le_pow_left₀ (sq_nonneg _) H.lower 3
  rw [root_squared_cube, mul_pow] at h
  rwa [Nat.cast_pow]

theorem Sizes.two_count (H : Sizes g n m d) : 2 ≤ d^3 :=
  H.two.trans (le_self_pow₀ (by have := H.two; omega) (by decide))

end CoulombDynamics.Fermion
