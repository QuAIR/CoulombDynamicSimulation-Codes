module

public import CoulombDynamics.Partition.Law

/-!
# Centered moments of a color load

Only the even moment is transferred from the independent color law. The
moment generating function is estimated under independent colors alone.
No exponential-moment hypothesis is imposed on the limited seed.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Load

open Finset Real ColorWord
open scoped Classical Nat BigOperators

variable {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
  {b n k : ℕ} [NeZero b] {θ : ℝ}

def records (c : V → ZMod b) (j : ZMod b) := univ.filter fun v => c v = j

def count (c : V → ZMod b) (j : ZMod b) := (records c j).card

def meanLoad (V : Type*) [Fintype V] (b : ℕ) : ℝ := Fintype.card V / (b : ℝ)

def centered (j x : ZMod b) : ℝ := (if x = j then 1 else 0) - (b : ℝ)⁻¹

def deviation (θ : ℝ) (j : ZMod b) (c : V → ZMod b) :=
  θ * ((count c j : ℝ) - meanLoad V b)

omit [DecidableEq V] [NeZero b] in
theorem deviation_eq (θ : ℝ) (j : ZMod b) (c : V → ZMod b) :
    deviation θ j c = ∑ v, θ * centered j (c v) := by
  rw [← mul_sum]
  simp only [deviation, count, records, meanLoad, centered, sum_sub_distrib,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_univ, div_eq_mul_inv]

omit [DecidableEq V] [NeZero b] in
theorem deviation_pow (θ : ℝ) (j : ZMod b) (c : V → ZMod b) (k : ℕ) :
    deviation θ j c ^ k =
      ∑ p : Fin k → V, ∏ i, θ * centered j (c (p i)) := by
  rw [deviation_eq, ← Fintype.prod_sum (fun _ : Fin k => fun v => θ * centered j (c v)),
    prod_const, card_univ, Fintype.card_fin]

theorem transfer {C : Ω → V → ZMod b} (hC : LocalLaw C n)
    (θ : ℝ) (j : ZMod b) (hk : k ≤ n) :
    (𝔼 w, deviation θ j (C w) ^ k) = 𝔼 c : V → ZMod b, deviation θ j c ^ k := by
  simp_rw [deviation_pow]
  rw [expect_sum_comm, expect_sum_comm (univ : Finset (V → ZMod b))]
  refine sum_congr rfl fun p _ => ?_
  have hp : (univ.image p).card ≤ n :=
    card_image_le.trans (by simpa using hk)
  exact hC _ hp (fun c => ∏ i, θ * centered j (c (p i)))
    (fun _ _ he => prod_congr rfl fun i _ => by rw [he _ (mem_image_of_mem _ (mem_univ _))])

theorem one_site (θ : ℝ) (j : ZMod b) :
    (𝔼 x, exp (θ * centered j x)) =
      (1 + (exp θ - 1) / b) * exp (-θ / b) := by
  have hs (x : ZMod b) : exp (θ * centered j x) =
      (1 + if x = j then exp θ - 1 else 0) * exp (-θ / b) := by
    by_cases hx : x = j
    · simp only [centered, hx, ite_true, add_sub_cancel]
      rw [show θ * (1 - (b : ℝ)⁻¹) = θ + -θ / b by ring, exp_add]
    · simp only [centered, hx, ite_false, zero_sub, add_zero, one_mul]
      congr 1
      ring
  simp_rw [hs]
  rw [← expect_mul, expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
    sum_ite_eq', ite_eq_left (mem_univ _), ZMod.card]

theorem one_site_bound (hθ : |θ| ≤ 1) (j : ZMod b) :
    (𝔼 x, exp (θ * centered j x)) ≤ exp (θ ^ 2 / b) := by
  have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have h : exp θ - 1 ≤ θ + θ ^ 2 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hθ)).2]
  rw [one_site]
  have h₁ : 1 + (exp θ - 1) / b ≤ exp ((θ + θ ^ 2) / b) := by
    rw [add_comm]
    exact (add_le_add_left (div_le_div_of_nonneg_right h hb.le) _).trans (add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem iid_mgf (V : Type*) [Fintype V] [DecidableEq V] (hθ : |θ| ≤ 1) (j : ZMod b) :
    (𝔼 c : V → ZMod b, exp (deviation θ j c)) ≤ exp (meanLoad V b * θ ^ 2) := by
  have he : (𝔼 c : V → ZMod b, exp (deviation θ j c)) =
      (𝔼 x, exp (θ * centered j x)) ^ Fintype.card V := by
    simp_rw [deviation_eq, Real.exp_sum]
    rw [Fintype.expect_eq_sum_div_card,
      ← Fintype.prod_sum (fun _ : V => fun x => exp (θ * centered j x)),
      prod_const, card_univ, Fintype.card_fun, Nat.cast_pow,
      Fintype.expect_eq_sum_div_card, div_pow]
  rw [he]
  refine (pow_le_pow_left₀ (expect_nonneg fun _ _ => (exp_pos _).le) (one_site_bound hθ j)
    (Fintype.card V)).trans_eq ?_
  rw [← exp_natCast_mul, meanLoad]
  congr 1
  ring

theorem even_power (x : ℝ) (Q : ℕ) :
    x ^ (2 * Q) ≤ (exp x + exp (-x)) * (2 * Q) ! := by
  rcases le_total 0 x with hx | hx
  · exact ((div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ hx (2 * Q))).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (exp_pos _).le) (by positivity))
  · have h := (div_le_iff₀ (by positivity : 0 < ((2 * Q) ! : ℝ))).mp
      (pow_div_factorial_le_exp _ (neg_nonneg.mpr hx) (2 * Q))
    rw [pow_mul, neg_sq, ← pow_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (exp_pos _).le)
      (by positivity))

theorem even_moment {C : Ω → V → ZMod b} (hC : LocalLaw C n)
    (hθ : |θ| ≤ 1) (j : ZMod b) {Q : ℕ} (hQ : 2 * Q ≤ n) :
    (𝔼 w, deviation θ j (C w) ^ (2 * Q)) ≤
      2 * exp (meanLoad V b * θ ^ 2) * (2 * Q) ! := by
  rw [transfer hC θ j hQ]
  refine (expect_le_expect fun c _ => even_power (deviation θ j c) Q).trans ?_
  have hm (c : V → ZMod b) : -deviation θ j c = deviation (-θ) j c := by
    rw [deviation, deviation, neg_mul]
  simp_rw [hm]
  rw [← expect_mul, expect_add_distrib, two_mul (exp _)]
  refine mul_le_mul_of_nonneg_right (add_le_add (iid_mgf V hθ j) ?_) (by positivity)
  simpa only [neg_sq] using iid_mgf V (show |-θ| ≤ 1 by rwa [abs_neg]) j

end CoulombDynamics.Partition.Load
