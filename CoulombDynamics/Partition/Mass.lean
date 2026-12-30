module

public import CoulombDynamics.Partition.Assembly
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite exponential estimate for a color moment

The weighted mass includes a factor `L` for each unit of excess. We evaluate
the generating polynomial at a positive radius before estimating it. This
gives the required coefficient estimate without infinite series of words.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Real
open scoped Classical Nat

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {slots b q k : ℕ} {ξ β L x : ℝ}

def mass (I V : Type*) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (slots : ℕ) (ξ L : ℝ) (b : ℕ) [NeZero b] : ℝ :=
  ∑ e : I → Edge V, weighted slots ξ L b e

def blockPolynomial (k : ℕ) (β x : ℝ) : ℝ :=
  ∑ t ∈ range (k + 1), blockBound β t * x ^ t / t !

theorem blockPolynomial_nonneg (k : ℕ) (hβ : 0 ≤ β) (hx : 0 ≤ x) :
    0 ≤ blockPolynomial k β x :=
  sum_nonneg fun _ _ => div_nonneg (mul_nonneg (blockBound_nonneg hβ _) (pow_nonneg hx _))
    (by positivity)

theorem ordered_sum (m : ℕ)
    (hs : Fintype.card V ≤ slots) (hpos : 0 < slots)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hscale : Fintype.card I * L * β / (slots : ℝ) ≤ 1 / 2) (hx : 0 ≤ x) :
    (∑ e : I → Edge V, ∑ g : I → Fin m, grouped slots ξ β L e g) * x ^ Fintype.card I ≤
      (Fintype.card I) ! * blockPolynomial (Fintype.card I) β x ^ m := by
  have hw := group_weight (I := I) (J := Fin m) (fun t => blockBound β t * x ^ t)
    (fun t => mul_nonneg (blockBound_nonneg hβ t) (pow_nonneg hx t))
  simp only [prod_mul_distrib, prod_pow_eq_pow_sum, size_sum, Fintype.card_fin] at hw
  rw [sum_comm, sum_mul]
  exact (sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_right (grouped_sum g hs hpos hξ hξ' hβ hL hscale)
      (pow_nonneg hx _)).trans hw

/-- The exponential formula, truncated in both size and number of blocks. -/
theorem mass_bound [NeZero b]
    (hs : Fintype.card V ≤ slots) (hpos : 0 < slots)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hb : b ≤ β) (hL : 0 ≤ L)
    (hscale : Fintype.card I * L * β / (slots : ℝ) ≤ 1 / 2) (hx : 0 ≤ x) :
    mass I V slots ξ L b * x ^ Fintype.card I ≤
      (Fintype.card I) ! * exp (blockPolynomial (Fintype.card I) β x) := by
  have hβ := (Nat.cast_nonneg b).trans hb
  have he := sum_le_exp_of_nonneg (blockPolynomial_nonneg (Fintype.card I) hβ hx)
    (Fintype.card I + 1)
  have h := sum_le_sum (s := univ) (fun (e : I → Edge V) _ => ordered_expansion slots hξ hL hb e)
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hx _)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left he (by positivity)))
  rw [sum_comm, sum_mul, mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [← sum_div, div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (ordered_sum m hs hpos hξ hξ' hβ hL hscale hx) (by positivity)

theorem blockPolynomial_eq (k : ℕ) (β x : ℝ) :
    blockPolynomial k β x = β * ∑ t ∈ Ico 2 (k + 1), (24 * x) ^ t := by
  have hset : Ico 2 (k + 1) = (range (k + 1)).filter (2 ≤ ·) := by ext; simp [and_comm]
  rw [blockPolynomial, hset, sum_filter, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : 2 ≤ t
  · rw [blockBound, ite_eq_left ht, ite_eq_left ht, mul_pow]
    field_simp
  · simp [blockBound, ht]

/-- The radius at which to evaluate the component count. -/
def radius (q : ℕ) (β : ℝ) : ℝ := √((q : ℝ) / β) / 48

theorem radius_pos (hq : 0 < q) (hβ : 0 < β) : 0 < radius q β := by
  unfold radius
  positivity

theorem block_at_radius (k : ℕ) (hq : 0 < q) (hβ : q ≤ β) :
    blockPolynomial k β (radius q β) ≤ (q : ℝ) / 2 := by
  have hb : 0 < β := (Nat.cast_pos.mpr hq).trans_le hβ
  have hsq : √((q : ℝ) / β) ≤ 1 := sqrt_le_one.mpr ((div_le_one hb).mpr hβ)
  have hz : 24 * radius q β ≤ 1 / 2 := by unfold radius; linarith
  have he : β * (24 * radius q β) ^ 2 = (q : ℝ) / 4 := by
    rw [radius, mul_pow, div_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  rw [blockPolynomial_eq]
  refine (mul_le_mul_of_nonneg_left
    (geom_sum_Ico_le_of_lt_one (mul_nonneg (by norm_num) (radius_pos hq hb).le)
      (by linarith)) hb.le).trans ?_
  rw [← mul_div_assoc, he, div_le_iff₀ (by linarith)]
  nlinarith

/-- Uniform coefficient bound for all degrees up to twice the truncation order. -/
theorem mass_radius [NeZero b]
    (hs : Fintype.card V ≤ slots) (hpos : 0 < slots)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hb : b ≤ β) (hL : 0 ≤ L)
    (hq : 0 < q) (hβ : q ≤ β) (hk : Fintype.card I ≤ 2 * q)
    (hscale : 4 * q * L * β ≤ (slots : ℝ)) :
    mass I V slots ξ L b * radius q β ^ Fintype.card I ≤
      (Fintype.card I) ! * exp ((q : ℝ) / 2) := by
  have hβ' := (Nat.cast_pos.mpr hq).trans_le hβ
  have hc : (Fintype.card I : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk
  have hs' : Fintype.card I * L * β / (slots : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hL) hβ'.le
    linarith
  exact (mass_bound hs hpos hξ hξ' hb hL hs' (radius_pos hq hβ').le).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (block_at_radius _ hq hβ)) (by positivity))

theorem mass_nonneg (I V : Type*) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (slots : ℕ) (hξ : 0 ≤ ξ) (hL : 0 ≤ L) (b : ℕ) [NeZero b] :
    0 ≤ mass I V slots ξ L b :=
  sum_nonneg fun _ _ => weighted_nonneg _ hξ hL _ _

end CoulombDynamics.Partition.ColorWord
