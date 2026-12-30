module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting unordered supports

An occurrence of size `d i + 2` is chosen as a set. The factorials retained
by the binomial coefficients absorb large excess sizes. We use the bound on
a single term in the exponential series, also with argument `a/t`, in place
of a logarithmic convexity argument.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Real
open scoped Nat

variable {I : Type*} [Fintype I] {t u a l : ℕ}

/-- The standard factorial estimate with no positivity condition on the index. -/
theorem self_pow_le (n : ℕ) : (n : ℝ) ^ n ≤ exp 1 ^ n * n ! := by
  have h := pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  rw [div_le_iff₀ (by positivity)] at h
  rwa [← exp_natCast_mul, mul_one]

theorem average_power (d : I → ℕ) (ht : 0 < t) (ht' : Fintype.card I = t)
    (ha : ∑ i, d i = a) :
    ((a : ℝ) / t) ^ a ≤ exp 1 ^ a * ∏ i, (((d i + 2) ! : ℕ) : ℝ) := by
  let x : ℝ := a / (t : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have h (i : I) : x ^ d i ≤ exp x * (((d i + 2) ! : ℕ) : ℝ) := by
    refine ((div_le_iff₀ (by positivity : 0 < ((d i)! : ℝ))).mp (pow_div_factorial_le_exp x hx (d i))).trans ?_
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
      (exp_pos _).le
  have hp := prod_le_prod₀ (s := univ) (fun i _ => pow_nonneg hx (d i)) (fun i _ => h i)
  rw [prod_pow_eq_pow_sum, ha, prod_mul_distrib, prod_const, card_univ, ht',
    ← exp_natCast_mul, show t * x = (a : ℝ) by unfold x; field_simp] at hp
  rwa [← exp_natCast_mul, mul_one]

theorem ratio_power (d : I → ℕ) (ht : 0 < t) (ht' : Fintype.card I = t)
    (ha : ∑ i, d i = a) (hu : u + l = t + a) :
    (u : ℝ) ^ l ≤ (t : ℝ) ^ l * (2 * exp 1) ^ a *
      ∏ i, (((d i + 2) ! : ℕ) : ℝ) := by
  let x : ℝ := a / (t : ℝ)
  let p := ∏ i, (((d i + 2) ! : ℕ) : ℝ)
  have hp : 1 ≤ p := Finset.one_le_prod₀ fun i _ => by
    exact_mod_cast (show 1 ≤ (d i + 2)! from Nat.factorial_pos _)
  have hx : 0 ≤ x := by unfold x; positivity
  have hmax : max 1 x ^ a ≤ exp 1 ^ a * p := by
    rcases le_total x 1 with h | h
    · rw [max_eq_left h, one_pow]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_exp (by norm_num))) hp
    · rw [max_eq_right h]
      exact average_power d ht ht' ha
  have hmain : (u : ℝ) ^ l ≤ (t : ℝ) ^ l * (2 * max 1 x) ^ a := by
    have hbase : 1 ≤ 2 * max 1 x := by linarith [le_max_left (1 : ℝ) x]
    by_cases h : u ≤ t
    · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) l).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hbase))
    have hratio : (u : ℝ) ≤ t * (2 * max 1 x) := by
      have htpos : 0 < (t : ℝ) := by positivity
      have he : (t : ℝ) * (1 + x) = t + (a : ℝ) := by unfold x; field_simp
      refine (show (u : ℝ) ≤ t + (a : ℝ) by exact_mod_cast (show u ≤ t + a by omega)).trans ?_
      rw [← he]
      exact mul_le_mul_of_nonneg_left
        (by linarith [le_max_left (1 : ℝ) x, le_max_right (1 : ℝ) x]) htpos.le
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hratio l).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (by omega)) (by positivity)
  rw [mul_pow] at hmain
  refine hmain.trans ?_
  rw [mul_pow (2 : ℝ)]
  change _ ≤ _ * (_ * _) * p
  calc
    _ ≤ (t : ℝ) ^ l * (2 ^ a * (exp 1 ^ a * p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax (by positivity)) (by positivity)
    _ = _ := by ring

theorem label_power (ht : 0 < t) (hu : u ≤ t + a) :
    (u : ℝ) ^ t ≤ (t : ℝ) ^ t * exp 1 ^ a := by
  have h1 : (u : ℝ) ≤ t * exp ((a : ℝ) / t) := by
    have h2 : (t : ℝ) * ((a : ℝ) / t + 1) = t + (a : ℝ) := by field_simp; ring
    refine (show (u : ℝ) ≤ t + (a : ℝ) by exact_mod_cast hu).trans ?_
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 t).trans_eq ?_
  rw [mul_pow, ← exp_natCast_mul, ← exp_natCast_mul, mul_one]
  congr 2
  field_simp

/-- The full factorial estimate, including the excess factor. -/
theorem unordered_factorial_bound (d : I → ℕ) (ht : 0 < t) (ht' : Fintype.card I = t)
    (ha : ∑ i, d i = a) (hu : u + l = t + a) :
    (u : ℝ) ^ (2 * t + a) / ((u ! : ℝ) * ∏ i, (((d i + 2) ! : ℕ) : ℝ)) ≤
      (exp 1 * t) ^ t * t ^ l * (2 * exp 1 ^ 3) ^ a := by
  have h1 : (u : ℝ) ^ u ≤ (exp 1 ^ t * exp 1 ^ a) * u ! := by
    refine (self_pow_le u).trans ?_
    rw [← pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_exp (by norm_num)) (by omega)) (by positivity)
  rw [div_le_iff₀ (by positivity), show 2 * t + a = u + t + l by omega, pow_add, pow_add]
  have h2 := label_power (u := u) (a := a) ht (by omega)
  have h3 := ratio_power d ht ht' ha hu
  refine (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
    (by positivity) (by positivity)).trans_eq ?_
  ring

/-- Counting choices of the label set and unordered supports on those labels. -/
theorem unordered_bound (s : ℕ) (d : I → ℕ) (ht : 0 < t) (ht' : Fintype.card I = t)
    (ha : ∑ i, d i = a) (hu : u + l = t + a) :
    (s.choose u : ℝ) * (∏ i, (u.choose (d i + 2) : ℝ)) ≤
      (s : ℝ) ^ u * ((exp 1 * t) ^ t * t ^ l * (2 * exp 1 ^ 3) ^ a) := by
  have hp : ∀ i, (u.choose (d i + 2) : ℝ) ≤
      (u : ℝ) ^ (d i + 2) / ((d i + 2) ! : ℝ) :=
    fun _ => Nat.choose_le_pow_div _ _
  have hsum : ∑ i, (d i + 2) = 2 * t + a := by
    rw [sum_add_distrib, ha, sum_const, card_univ, smul_eq_mul, ht']
    omega
  refine (mul_le_mul (Nat.choose_le_pow_div _ _)
    (prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hp i))
    (by positivity) (by positivity)).trans ?_
  rw [prod_div_distrib, prod_pow_eq_pow_sum, hsum, div_mul_div_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (unordered_factorial_bound d ht ht' ha hu) (by positivity)

end CoulombDynamics.Partition.ColorWord
