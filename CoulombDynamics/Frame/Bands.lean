module

public import Mathlib

/-!
# Collision paths and inverse energy bands

The auxiliary scale `u i` is the square root of the relative band radius, so
the radius is `D² (u i)²`. The initial and low-pass terminal scales are one.
Using square roots of the scales as coordinates makes the cancellation an
exact telescoping product.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

/-- Radius of an inverse-energy band. -/
def radius (D u : ℝ) := D ^ 2 * u ^ 2

/-- Energy window for the collision between two consecutive cumulative gaps. -/
def window (D u v : ℝ) := 2 * D * u * v

theorem radius_mono {D u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    radius D u ≤ radius D v :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv 2) (sq_nonneg D)

/-- The two cumulative gaps can have opposite signs. -/
theorem collision_window {D u v x y : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hx : |x| ≤ 2 * radius D u) (hy : |y| ≤ 2 * radius D v) :
    |y - x| ≤ window D u v ^ 2 := by
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hu' : radius D u ≤ radius D (u * v) :=
    radius_mono hu0 (le_mul_of_one_le_right hu0 hv)
  have hv' : radius D v ≤ radius D (u * v) :=
    radius_mono hv0 (le_mul_of_one_le_left hv0 hu)
  calc
    |y - x| ≤ |y| + |x| := abs_sub _ _
    _ ≤ 2 * radius D v + 2 * radius D u := add_le_add hy hx
    _ ≤ 4 * radius D (u * v) := by linarith
    _ = window D u v ^ 2 := by unfold radius window; ring

theorem window_ge_one {D u v : ℝ} (hD : 1 ≤ D) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    1 ≤ window D u v := by
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 2) hD) hu) hv

theorem attenuation {r x : ℝ} (hr : 0 < r) (h : r < |x|) :
    |r / x| ≤ 1 ∧ r⁻¹ * (r / x) = 1 / x := by
  constructor
  · rw [abs_div, abs_of_pos hr]
    exact (div_le_one (hr.trans h)).mpr h.le
  · rw [← mul_div_assoc, inv_mul_cancel₀ hr.ne']

/-- Closed top and open bottom endpoints place every large gap into
exactly one dyadic band, including powers of two. -/
theorem dyadic_unique {r x : ℝ} (hr : 0 < r) {a b : ℕ}
    (ha : r * 2 ^ a < |x| ∧ |x| ≤ r * 2 ^ (a + 1))
    (hb : r * 2 ^ b < |x| ∧ |x| ≤ r * 2 ^ (b + 1)) : a = b := by
  have m : Monotone (fun k : ℕ => r * (2 : ℝ) ^ k) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hr.le
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((not_lt_of_ge (ha.2.trans (m h))) hb.1)
  · exact h
  · exact False.elim ((not_lt_of_ge (hb.2.trans (m h))) ha.1)

theorem dyadic_exists {r x : ℝ} {J : ℕ} (hlo : r < |x|) (hhi : |x| ≤ r * 2 ^ J) :
    ∃ a < J, r * 2 ^ a < |x| ∧ |x| ≤ r * 2 ^ (a + 1) := by
  induction J with
  | zero => simp at hhi; exact False.elim (not_lt_of_ge hhi hlo)
  | succ J ih =>
    rcases lt_or_ge (r * 2 ^ J) |x| with h | h
    · exact ⟨J, Nat.lt_succ_self J, h, hhi⟩
    · obtain ⟨a, ha, ha'⟩ := ih h
      exact ⟨a, Nat.lt_succ_of_lt ha, ha'⟩

theorem dyadic_radius (D : ℝ) (a : ℕ) :
    radius D (Real.sqrt (2 ^ a)) = D ^ 2 * 2 ^ a := by
  unfold radius
  rw [Real.sq_sqrt (by positivity)]

/-- Charge a window with its following inverse. -/
def charge (C D u v : ℝ) := C * window D u v / radius D v

theorem charge_cancel {D v : ℝ} (hD : 0 < D) (hv : 0 < v) (C u : ℝ) :
    charge C D u v * v = 2 * C / D * u := by
  unfold charge window radius
  field_simp

/-- After processing a prefix, exactly one endpoint scale is left over. -/
theorem prefix_cancel {D : ℝ} (hD : 0 < D) (C : ℝ)
    (u : ℕ → ℝ) (hu : ∀ j, 1 ≤ u j) (k : ℕ) :
    (∏ i ∈ Finset.range k, charge C D (u i) (u (i + 1))) * u k =
      (2 * C / D) ^ k * u 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < u (k + 1) := lt_of_lt_of_le zero_lt_one (hu _)
    rw [Finset.prod_range_succ, mul_assoc, charge_cancel hD hp, mul_left_comm, ih,
      pow_succ]
    ring

/-- An inverse chain with a high-pass terminal filter costs at most
`(2C / D)^k`, independently of the intermediate energies. -/
theorem inverse_path {C D : ℝ} (hC : 0 ≤ C) (hD : 0 < D)
    (u : ℕ → ℝ) (hu : ∀ j, 1 ≤ u j) (h0 : u 0 = 1) (k : ℕ) :
    (∏ i ∈ Finset.range k, charge C D (u i) (u (i + 1))) ≤ (2 * C / D) ^ k := by
  have hu' : 0 < u k := lt_of_lt_of_le zero_lt_one (hu k)
  apply (mul_le_mul_iff_left₀ hu').mp
  rw [prefix_cancel hD C u hu, h0, mul_one]
  exact le_mul_of_one_le_right (by positivity) (hu k)

/-- The sole chain ending in a low-pass term is missing its last inverse.
The price is exactly `D²` after inserting a unit terminal scale. -/
theorem retained_path {D : ℝ} (hD : 0 < D) (C : ℝ)
    (u : ℕ → ℝ) (hu : ∀ j, 1 ≤ u j) (h0 : u 0 = 1) (k : ℕ) :
    (∏ i ∈ Finset.range k, charge C D (u i) (u (i + 1))) *
        (C * window D (u k) 1) =
      D ^ 2 * (2 * C / D) ^ (k + 1) := by
  have h := prefix_cancel hD C u hu k
  rw [h0, mul_one] at h
  unfold window
  rw [pow_succ _ k, ← h]
  field_simp

/-- The product of inverse-chain bounds depends only on total degree. -/
theorem chains_charge {α : Type*} (s : Finset α) (degrees : α → ℕ) (weights : α → ℝ)
    {b : ℝ} (hw : ∀ i ∈ s, 0 ≤ weights i) (hb : ∀ i ∈ s, weights i ≤ b ^ degrees i) :
    ∏ i ∈ s, weights i ≤ b ^ (∑ i ∈ s, degrees i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ hw hb

end CoulombDynamics.Frame
