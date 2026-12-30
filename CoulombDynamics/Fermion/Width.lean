module

public import CoulombDynamics.Fermion.Size

/-!
# Choosing an integral packet width

The three upper bounds enforce geometric packing, coherent phases and
small nonlinear response, respectively. At least one is attained up to
the factor of two from rounding down.
-/

@[expose] public section

noncomputable section

open CoulombDynamics.Model (Parameters)

namespace CoulombDynamics.Fermion

variable {n m g d r : ℕ} {p : Parameters} {h δ : ℝ}

theorem width_time_bounds (hn : 0 < n) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hh : 0 < h) (ht : h ≤ (δ^2 / 4) * p.side / n) :
    2 * (root n * Real.sqrt h) ≤ δ * p.side ∧ 2 * (n * h) ≤ δ * p.side := by
  have hs := p.side_pos
  have h₀ : 4 * ((n : ℝ) * h) ≤ δ^2 * p.side := by
    linarith [(le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp ht]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hh.le, mul_pow δ]
    have h₁ := mul_le_mul_of_nonneg_right (root_squared_le hn) hh.le
    have h₂ := mul_le_mul_of_nonneg_left (le_self_pow₀ p.side_ge (by decide : 2 ≠ 0))
      (sq_nonneg δ)
    linarith
  have h₁ : δ^2 ≤ δ := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₁ hs.le, mul_pos hδ hs]

structure Width (n m d r : ℕ) (p : Parameters) (h δ : ℝ) : Prop where
  positive : 0 < r
  space : 8 * (pitch : ℝ) * d * r ≤ m
  speed : root n * Real.sqrt h * r ≤ δ * p.side
  window : n * h * r ≤ δ * p.side
  tight : (m : ℝ) ≤ 16 * pitch * d * (r : ℝ) ∨
    δ * p.side ≤ 2 * (root n * Real.sqrt h) * r ∨
    δ * p.side ≤ 2 * (n * h) * r

theorem width_exists (H : Sizes g n m d) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hh : 0 < h) (ht : h ≤ (δ^2 / 4) * p.side / n) : ∃ r, Width n m d r p h δ := by
  have hn := H.positive
  have hp : 0 < pitch := pitch_ge
  have hd : 0 < d := by have := H.two; omega
  have hx := root_pos hn
  have h₁ : 0 < 8 * (pitch : ℝ) * d := by positivity
  have h₂ : 0 < root n * Real.sqrt h := by positivity
  have h₃ : 0 < (n : ℝ) * h := by positivity
  have hr : 2 * (8 * (pitch : ℝ) * d) ≤ m := by
    have he : 16 * (pitch : ℝ) * d ≤ m := by exact_mod_cast H.room
    linarith
  obtain ⟨h₄,h₅⟩ := width_time_bounds hn hδ hδ' hh ht
  let f := min ((m : ℝ) / (8 * pitch * (d : ℝ)))
    (min (δ * p.side / (root n * Real.sqrt h)) (δ * p.side / (n * h)))
  have hf : 2 ≤ f := le_min ((le_div_iff₀ h₁).mpr hr)
    (le_min ((le_div_iff₀ h₂).mpr h₄) ((le_div_iff₀ h₃).mpr h₅))
  obtain ⟨htwo,hup,hlo⟩ := floor_bounds hf
  unfold f at hup hlo
  rw [le_min_iff, le_min_iff, le_div_iff₀ h₁, le_div_iff₀ h₂, le_div_iff₀ h₃] at hup
  rw [min_le_iff, min_le_iff, div_le_iff₀ h₁, div_le_iff₀ h₂, div_le_iff₀ h₃] at hlo
  refine ⟨⌊f⌋₊, by omega, ?_, ?_, ?_, ?_⟩
  · exact (mul_comm _ _).le.trans hup.1
  · exact (mul_comm _ _).le.trans hup.2.1
  · exact (mul_comm _ _).le.trans hup.2.2
  rcases hlo with e | e | e
  · left
    exact e.trans_eq (by unfold f; ring)
  · right; left
    exact e.trans_eq (by unfold f; ring)
  right; right
  exact e.trans_eq (by unfold f; ring)

theorem Width.cutoff (L : Width n m d r p h δ) : pitch * d * (4*r) ≤ m := by
  have h₁ : 8 * pitch * d * r ≤ m := by exact_mod_cast L.space
  rw [show pitch*d*(4*r) = 4*(pitch*d*r) by ring]
  rw [show 8*pitch*d*r = 8*(pitch*d*r) by ring] at h₁
  omega

theorem Width.coherence (L : Width n m d r p h δ) (H : Sizes g n m d)
    (hh : 0 < h) (hδ : 0 < δ) (hδ' : δ ≤ 1/1024) :
    384 * ((pitch * d * (4*r) : ℕ) : ℝ) * ((4*r : ℕ) : ℝ) * h / p.side ^ 2 ≤ 1 := by
  have hs := p.side_pos
  have hx := root_pos H.positive
  have h₁ := pow_le_pow_left₀ (by positivity) L.speed 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hh.le, mul_pow δ] at h₁
  have h₂ : 6144 * δ^2 ≤ 1 := by nlinarith
  rw [div_le_iff₀ (by positivity : 0 < p.side ^ 2), one_mul]
  push_cast
  calc
    _ = 6144 * ((pitch : ℝ) * d) * h * (r : ℝ)^2 := by ring
    _ ≤ 6144 * (root n ^ 2) * h * (r : ℝ)^2 := by gcongr; exact H.upper
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg p.side)]

end CoulombDynamics.Fermion
