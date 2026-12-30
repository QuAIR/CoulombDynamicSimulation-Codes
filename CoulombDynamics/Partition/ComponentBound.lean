module

public import CoulombDynamics.Partition.Shapes
public import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the cost of one component

We take finite geometric sums over the excess and each edge size independently.
Only `2 ≤ t` components receive positive weight. The factorial in the final
bound cancels the ordering factor for each block of a labelled partition.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Real
open scoped Classical BigOperators Nat

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {slots t : ℕ} {ξ β L : ℝ}

/-- Finite geometric bound, including zero ratio and an empty range. -/
theorem geometric {z c : ℝ} (hz : 0 ≤ z) (h : z < 1) (hc : 1 ≤ c * (1 - z))
    (n : ℕ) : ∑ i ∈ range n, z ^ i ≤ c := by
  have h' := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hz h
  rw [Nat.Ico_zero_eq_range, pow_zero] at h'
  exact h'.trans ((div_le_iff₀ (by linarith)).mpr hc)

theorem size_geom (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (n : ℕ) :
    ∑ i ∈ range n, (2 * exp 1 ^ 3 * ξ) ^ i ≤ 4 / 3 := by
  have h3 : exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
  have h4 : 2 * exp 1 ^ 3 * ξ ≤ 1 / 4 := by
    have hb := mul_le_mul h3 hξ' hξ (by norm_num)
    linarith
  exact geometric (by positivity) (by linarith) (by linarith) n

/-- Sum over all possible excesses for one specified list of support sizes. -/
theorem fixed_sizes (d : I → ℕ) (s : Finset (I → Edge V))
    (hs : Fintype.card V ≤ slots) (hpos : 0 < slots)
    (hξ : 0 ≤ ξ) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (ht : 0 < t) (ht' : Fintype.card I = t)
    (hscale : t * L * β / (slots : ℝ) ≤ 1 / 2)
    (hv : ∀ e ∈ s, ∀ i, (e i).val.card = d i + 2)
    (hu : ∀ e ∈ s, (sites e univ).card ≤ rowSize e univ) :
    (∑ e ∈ s, componentValue slots ξ β L e) ≤
      β * (exp 1 * t) ^ t * 2 * ∏ i, (2 * exp 1 ^ 3 * ξ) ^ d i := by
  let a := ∑ i, d i
  let E := fun e : I → Edge V => excess e univ
  have hr (e : I → Edge V) (he : e ∈ s) : rowSize e univ = t + a := by
    rw [shape_rows e d (hv e he), ht']
  have hm : ∀ e ∈ s, E e ∈ range (t + a + 1) := by
    intro e he
    unfold E excess
    rw [mem_range, hr e he]
    omega
  let z := t * L * β / (slots : ℝ)
  let X := β * (exp 1 * t) ^ t
  let Y := ∏ i, (2 * exp 1 ^ 3 * ξ) ^ d i
  have hsum : ∑ e ∈ s, componentValue slots ξ β L e ≤
      ∑ l ∈ range (t + a + 1), X * z ^ l * Y := by
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_le_sum fun l hl => ?_
    have hl' : t + a - l + l = t + a := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hl))
    refine shape_sum d _ hs hpos hξ hβ hL ht ht' (show ∑ i, d i = a from rfl) hl'
      (fun e he => hv e (mem_filter.mp he).1) ?_
    intro e he
    obtain ⟨he, hl⟩ := mem_filter.mp he
    have h := hu e he
    rw [hr e he] at h
    unfold E excess at hl
    rw [hr e he] at hl
    omega
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 / 2 := hscale
  refine hsum.trans ?_
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (geometric hz (by linarith) (show 1 ≤ 2 * (1 - z) by linarith) _)
      (by unfold X; positivity)) (by unfold Y; positivity)

/-- The retained envelope of an arbitrary admissible component. -/
theorem sum_valid (hs : Fintype.card V ≤ slots) (hpos : 0 < slots)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (ht : 0 < t) (ht' : Fintype.card I = t)
    (hscale : t * L * β / (slots : ℝ) ≤ 1 / 2) :
    (∑ e : I → Edge V with valid e, componentValue slots ξ β L e) ≤
      β * (exp 1 * t) ^ t * 2 * (4 / 3) ^ t := by
  let D := fun e : I → Edge V => fun i => (e i).val.card - 2
  let n := Fintype.card V + 1
  let R := Fintype.piFinset (fun _ : I => range n)
  let s := univ.filter (valid (I := I) (V := V))
  have hm : ∀ e ∈ s, D e ∈ R := by
    intro e _
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (card_le_univ (e i).val)))
  let X := β * (exp 1 * t) ^ t * 2
  let z := 2 * exp 1 ^ 3 * ξ
  have hsum : (∑ e ∈ s, componentValue slots ξ β L e) ≤
      ∑ d ∈ R, X * ∏ i, z ^ d i := by
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_le_sum fun d _ => fixed_sizes d _ hs hpos hξ hβ hL ht ht' hscale ?_ ?_
    · intro e he i
      obtain ⟨he, hd⟩ := mem_filter.mp he
      rw [← hd]
      exact (Nat.sub_add_cancel ((mem_filter.mp he).2.1 i)).symm
    · intro e he
      exact (mem_filter.mp (mem_filter.mp he).1).2.2
  refine hsum.trans ?_
  rw [← mul_sum, sum_prod_piFinset (range n) (fun _ : I => fun j => z ^ j),
    prod_const, card_univ, ht']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => by positivity) (size_geom hξ hξ' _) _) (by unfold X; positivity)

theorem absorb_exponential (ht : 0 < t) (hβ : 0 ≤ β) :
    β * (exp 1 * t) ^ t * 2 * (4 / 3) ^ t ≤ β * 24 ^ t * t ! := by
  have h2 : 2 ≤ (2 : ℝ) ^ t := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht
  have h3 : (exp 1 * t) ^ t ≤ (9 : ℝ) ^ t * t ! := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (self_pow_le t) (by positivity)).trans ?_
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by nlinarith [exp_one_lt_three, exp_pos 1]) _)
      (by positivity)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left h3 hβ) h2 (by norm_num) (by positivity))
    (by positivity)).trans_eq ?_
  calc
    _ = β * (9 * 2 * (4 / 3)) ^ t * t ! := by simp only [mul_pow]; ring
    _ = _ := by norm_num

def blockBound (β : ℝ) (t : ℕ) : ℝ := if 2 ≤ t then β * 24 ^ t * t ! else 0

theorem blockBound_nonneg (hβ : 0 ≤ β) (t : ℕ) : 0 ≤ blockBound β t := by
  unfold blockBound
  split <;> positivity

/-- Component bound for every index type, with trivial blocks assigned zero. -/
theorem sum_piece (hs : Fintype.card V ≤ slots) (hpos : 0 < slots)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hscale : Fintype.card I * L * β / (slots : ℝ) ≤ 1 / 2) :
    ∑ e : I → Edge V, piece slots ξ β L e ≤ blockBound β (Fintype.card I) := by
  by_cases h : 2 ≤ Fintype.card I
  · simp only [piece, h, true_and, ← sum_filter, blockBound, ite_true]
    exact (sum_valid hs hpos hξ hξ' hβ hL (by omega) rfl hscale).trans
      (absorb_exponential (by omega) hβ)
  · simp [piece, blockBound, h]

end CoulombDynamics.Partition.ColorWord
