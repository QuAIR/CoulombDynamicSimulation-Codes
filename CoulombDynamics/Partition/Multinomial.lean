module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Counting ordered groups of prescribed sizes

A function labels every position by a group, allowing empty fibers. Ordering
each fiber encodes the result as a bijection onto a disjoint union of finite
ordinals. Summing the count with arbitrary nonnegative weights gives the
finite exponential formula bound used in the word estimate.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset
open scoped Classical Nat

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Fiber (g : I → J) (j : J) := {i // g i = j}

def sizes (g : I → J) (j : J) := Fintype.card (Fiber g j)

omit [Fintype J] [DecidableEq I] in
theorem size_le (g : I → J) (j : J) : sizes g j ≤ Fintype.card I :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

omit [DecidableEq I] in
theorem size_sum (g : I → J) : ∑ j, sizes g j = Fintype.card I := by
  simpa only [Fintype.card_sigma, sizes, Fiber] using! Fintype.card_congr (Equiv.sigmaFiberEquiv g)

/-- The labels together with independent orderings within all groups. -/
abbrev Ordered (I : Type*) [Fintype I] (n : J → ℕ) :=
  Σ g : {g : I → J // sizes g = n}, ∀ j, Fiber g.val j ≃ Fin (n j)

def number (n : J → ℕ) (p : Ordered I n) : I ≃ Σ j, Fin (n j) :=
  (Equiv.sigmaFiberEquiv p.1.val).symm.trans (Equiv.sigmaCongrRight p.2)

omit [Fintype J] [DecidableEq I] in
theorem number_injective (n : J → ℕ) : Function.Injective (number (I := I) n) := by
  rintro ⟨g, p⟩ ⟨g', p'⟩ h
  have he : g = g' := Subtype.ext (funext fun i =>
    congrArg (fun e : I ≃ Σ j, Fin (n j) => (e i).1) h)
  subst g'
  have hp : p = p' := by
    funext j
    ext i
    obtain ⟨i, rfl⟩ := i
    have hi := congrArg (fun e : I ≃ Σ j, Fin (n j) => e i) h
    change @Sigma.mk J (fun j => Fin (n j)) (g.val i) (p (g.val i) ⟨i, rfl⟩) =
      @Sigma.mk J (fun j => Fin (n j)) (g.val i) (p' (g.val i) ⟨i, rfl⟩) at hi
    exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj hi).2)
  rw [hp]

theorem ordered_card (n : J → ℕ) : Fintype.card (Ordered I n) =
    (univ.filter (fun g : I → J => sizes g = n)).card * ∏ j, (n j) ! := by
  rw [Fintype.card_sigma]
  have hs (g : {g : I → J // sizes g = n}) :
      Fintype.card (∀ j, Fiber g.val j ≃ Fin (n j)) = ∏ j, (n j) ! := by
    rw [Fintype.card_pi]
    refine prod_congr rfl fun j _ => ?_
    have hj : Fintype.card (Fiber g.val j) = n j := congrFun g.property j
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hj), hj]
  simp_rw [hs]
  rw [sum_const, card_univ, Fintype.card_subtype, smul_eq_mul]

theorem multinomial_bound (n : J → ℕ) :
    (univ.filter (fun g : I → J => sizes g = n)).card * (∏ j, (n j) !) ≤
      (Fintype.card I) ! := by
  rw [← ordered_card]
  by_cases h : Nonempty (Ordered I n)
  · obtain ⟨p⟩ := h
    have hc := Fintype.card_le_of_injective _ (number_injective (I := I) n)
    rw [Fintype.card_equiv (number n p)] at hc
    exact hc
  · let := not_nonempty_iff.mp h
    simp

theorem fixed_group_weight (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (n : J → ℕ) :
    (∑ g : I → J with sizes g = n, ∏ j, w (sizes g j)) ≤
      (Fintype.card I) ! * ∏ j, (w (n j) / (n j) !) := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (multinomial_bound (I := I) n)
  rw [Nat.cast_mul, Nat.cast_prod] at hc
  rw [sum_congr rfl (fun g hg => congrArg (fun m : J → ℕ => ∏ j, w (m j))
    (mem_filter.mp hg).2), sum_const, nsmul_eq_mul, prod_div_distrib, ← mul_div_assoc]
  rw [le_div_iff₀ (prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_right_comm]
  exact mul_le_mul_of_nonneg_right hc (prod_nonneg fun _ _ => hw _)

/-- Sum over all labelings by a fixed set of groups. -/
theorem group_weight (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (∑ g : I → J, ∏ j, w (sizes g j)) ≤
      (Fintype.card I) ! * (∑ t ∈ range (Fintype.card I + 1), w t / t !) ^ Fintype.card J := by
  let s := range (Fintype.card I + 1)
  have hm : ∀ g ∈ (univ : Finset (I → J)), sizes g ∈ Fintype.piFinset (fun _ : J => s) :=
    fun g _ => Fintype.mem_piFinset.mpr fun j => mem_range.mpr (Nat.lt_succ_of_le (size_le g j))
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum (fun n _ => fixed_group_weight (I := I) w hw n)).trans_eq ?_
  rw [← mul_sum, sum_prod_piFinset s (fun _ : J => fun t => w t / t !), prod_const, card_univ]

end CoulombDynamics.Partition.ColorWord
