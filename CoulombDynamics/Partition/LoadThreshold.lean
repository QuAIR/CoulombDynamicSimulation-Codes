module

public import CoulombDynamics.Partition.LoadMoments

/-!
# Load rejection threshold and the even-moment tail

A parent accepted at the previous level need not have its nominal load.
Dividing its full acceptance threshold by the number of colors still leaves
seven square-root deviations of margin at the next level.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Load

open Finset Real ColorWord
open scoped Classical Nat BigOperators

variable {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
  {b n Q : ℕ} [NeZero b] {R : ℝ}

def cap (Q : ℕ) (R : ℝ) := R + 8 * √(Q * R)
def tilt (Q : ℕ) (R : ℝ) := √(Q / R)

def rate := 4 * exp (9 / 8) / 49

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem rate_le : rate ≤ 1 / 3 := by
  have h : exp (1 / 8) ≤ 1 + 1 / 8 + (1 / 8) ^ 2 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (by norm_num : |(1 / 8 : ℝ)| ≤ 1))).2]
  have h' := mul_le_mul exp_one_lt_three.le h (exp_pos _).le (by norm_num)
  rw [← exp_add, show (1 : ℝ) + 1 / 8 = 9 / 8 by norm_num] at h'
  unfold rate
  linarith

theorem root_le (hR : 64 * (Q : ℝ) ≤ R) : √(Q * R) ≤ R / 8 := by
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  rw [sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right hR hR0]⟩

theorem cap_le (hR : 64 * (Q : ℝ) ≤ R) : cap Q R ≤ 2 * R := by
  unfold cap
  linarith [root_le hR]

theorem cap_fits {m : ℕ} (hR : 64 * (Q : ℝ) ≤ R) (hm : m ≤ cap Q R) :
    m ≤ ⌊2 * R⌋₊ := Nat.le_floor (hm.trans (cap_le hR))

omit [NeZero b] in
theorem mean_le (V : Type*) [Fintype V] (hb : 64 ≤ b)
    (hn : Fintype.card V ≤ cap Q (b * R)) :
    meanLoad V b ≤ R + √(Q * R) := by
  have hb' : 64 ≤ (b : ℝ) := by exact_mod_cast hb
  have hb0 : 0 < (b : ℝ) := by linarith
  have h1 : 8 * √(b : ℝ) ≤ b := by
    have h2 : 8 ≤ √(b : ℝ) := (le_sqrt (by norm_num) hb0.le).mpr (by linarith)
    nlinarith [sq_sqrt hb0.le]
  rw [meanLoad, div_le_iff₀ hb0]
  unfold cap at hn
  rw [show (Q : ℝ) * (b * R) = b * (Q * R) by ring, sqrt_mul hb0.le] at hn
  nlinarith [mul_le_mul_of_nonneg_right h1 (sqrt_nonneg (Q * R))]

theorem tilt_mul (Q : ℕ) (hR : 0 < R) : tilt Q R * √(Q * R) = Q := by
  rw [tilt, ← sqrt_mul (by positivity), show (Q : ℝ) / R * (Q * R) = (Q : ℝ) ^ 2 by
    field_simp, Real.sqrt_sq (by positivity)]

theorem tilt_bound (hQ : 0 < Q) (hR : 64 * (Q : ℝ) ≤ R) : |tilt Q R| ≤ 1 / 8 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [tilt, abs_of_nonneg (sqrt_nonneg _), sqrt_le_iff]
  exact ⟨by norm_num, by rw [div_le_iff₀ hR0]; linarith⟩

theorem mgf_exponent {μ : ℝ} (hQ : 0 < Q) (hR : 64 * (Q : ℝ) ≤ R)
    (hμ : μ ≤ R + √(Q * R)) : μ * tilt Q R ^ 2 ≤ 9 * Q / 8 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hm : μ ≤ 9 * R / 8 := by linarith [root_le hR]
  rw [tilt, sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ hR0]
  nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg Q : 0 ≤ (Q : ℝ))]

theorem margin {m μ : ℝ} (hQ : 0 < Q) (hR : 64 * (Q : ℝ) ≤ R)
    (hμ : μ ≤ R + √(Q * R)) (hm : cap Q R < m) :
    7 * Q ≤ tilt Q R * (m - μ) := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hd : 7 * √(Q * R) ≤ m - μ := by unfold cap at hm; linarith
  have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ tilt Q R by unfold tilt; positivity)
  linarith [tilt_mul Q hR0]

theorem tail_cost (Q : ℕ) :
    2 * exp (9 * Q / 8) * (2 * Q) ! ≤ 2 * rate ^ Q * (7 * (Q : ℝ)) ^ (2 * Q) := by
  have hf : ((2 * Q) ! : ℝ) ≤ (2 * (Q : ℝ)) ^ (2 * Q) := by
    exact_mod_cast Nat.factorial_le_pow (2 * Q)
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
  rw [show 9 * (Q : ℝ) / 8 = Q * (9 / 8 : ℝ) by ring, Real.exp_natCast_mul,
    pow_mul, pow_mul, mul_assoc, mul_assoc (2 : ℝ) (rate ^ Q), ← mul_pow, ← mul_pow]
  unfold rate
  congr 2
  ring

theorem single_tail {C : Ω → V → ZMod b} (hC : LocalLaw C n)
    (hQ : 0 < Q) (hk : 2 * Q ≤ n) (hR : 64 * (Q : ℝ) ≤ R)
    (hμ : meanLoad V b ≤ R + √(Q * R)) (j : ZMod b) :
    (𝔼 w, if cap Q R < count (C w) j then (1 : ℝ) else 0) ≤ 2 * rate ^ Q := by
  have ht := even_moment hC ((tilt_bound hQ hR).trans (by norm_num)) j hk
  have hm : ∀ w : Ω, (if cap Q R < count (C w) j then (1 : ℝ) else 0) *
      (7 * (Q : ℝ)) ^ (2 * Q) ≤ deviation (tilt Q R) j (C w) ^ (2 * Q) := by
    intro w
    split
    · rename_i h
      rw [one_mul]
      exact pow_le_pow_left₀ (by positivity) (margin hQ hR hμ h) _
    · rw [zero_mul, pow_mul]
      positivity
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (7 * (Q : ℝ)) ^ (2 * Q))
  rw [expect_mul]
  refine (expect_le_expect (fun w _ => hm w)).trans (ht.trans (le_trans ?_ (tail_cost Q)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mgf_exponent hQ hR hμ)) (by norm_num))
    (by positivity)

end CoulombDynamics.Partition.Load
