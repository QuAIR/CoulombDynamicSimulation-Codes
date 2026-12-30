module

public import CoulombDynamics.Fermion.Projector

/-!
# Conditioning on one record

Contraction along an orbital removes precisely one label. The resulting
state is alternating on the other labels and has zero occupation in that
orbital. No normalization is applied to a conditional amplitude.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate

namespace CoulombDynamics.Fermion

variable {ι R : Type*} [DecidableEq R]

abbrev Remaining (j : R) := { i : R // i ≠ j }

/-- Restore one record to a list with that record omitted. -/
def restore (j : R) (a : ι) (x : Remaining j → ι) : R → ι :=
  (Equiv.funSplitAt j ι).symm (a, x)

@[simp] theorem restore_self (j : R) (a : ι) (x : Remaining j → ι) :
    restore j a x j = a := by simp [restore]

@[simp] theorem restore_ne (j : R) (a : ι) (x : Remaining j → ι) (i : Remaining j) :
    restore j a x i.val = x i := by simp [restore, i.property]

theorem restore_update (j : R) (a b : ι) (x : Remaining j → ι) :
    Function.update (restore j a x) j b = restore j b x := by
  funext k
  by_cases h : k = j
  · simp [h]
  exact (Function.update_of_ne h _ _).trans
    ((restore_ne j a x ⟨k, h⟩).trans (restore_ne j b x ⟨k, h⟩).symm)

theorem restore_update_ne (j : R) (a b : ι) (x : Remaining j → ι) (i : Remaining j) :
    Function.update (restore j a x) i.val b = restore j a (Function.update x i b) := by
  funext k
  by_cases h : k = j
  · simp [h, Ne.symm i.property]
  let t : Remaining j := ⟨k, h⟩
  change Function.update (restore j a x) i.val b t.val =
    restore j a (Function.update x i b) t.val
  by_cases hi : t = i
  · rw [hi, Function.update_self, restore_ne, Function.update_self]
  rw [Function.update_of_ne (mt Subtype.ext hi), restore_ne, restore_ne, Function.update_of_ne hi]

theorem restore_swap (j : R) (a : ι) (x : Remaining j → ι) (i k : Remaining j) :
    restore j a (x ∘ Equiv.swap i k) = restore j a x ∘ Equiv.swap i.val k.val := by
  funext l
  by_cases h : l = j
  · simp [h, Equiv.swap_apply_of_ne_of_ne (Ne.symm i.property) (Ne.symm k.property)]
  let t : Remaining j := ⟨l, h⟩
  change restore j a (x ∘ Equiv.swap i k) t.val = restore j a x (Equiv.swap i.val k.val t.val)
  by_cases hi : t = i
  · simp [hi]
  by_cases hk : t = k
  · simp [hk]
  rw [restore_ne, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi hk,
    Equiv.swap_apply_of_ne_of_ne (mt Subtype.ext hi) (mt Subtype.ext hk), restore_ne]

variable [Fintype ι]

/-- Partial scalar product with an orbital on the selected record. -/
def condition (j : R) (v : ι → ℂ) (ψ : (R → ι) → ℂ) (x : Remaining j → ι) : ℂ :=
  ∑ a, conj (v a) * ψ (restore j a x)

theorem Alternating.conditioned {ψ : (R → ι) → ℂ} (h : Alternating ψ) (j : R) (v : ι → ℂ) :
    Alternating (condition j v ψ) := by
  intro i k hik x
  simp [Fermion.condition, restore_swap, h i.val k.val (mt Subtype.ext hik)]

theorem condition_slot (j : R) (v : ι → ℂ) (X : Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) :
    condition j v (slot j X ψ) = condition j (Xᴴ *ᵥ v) ψ := by
  funext x
  let f : ι → ℂ := fun a => ψ (restore j a x)
  change _ = pair (Xᴴ *ᵥ v) f
  rw [← pair_mulVec_adj]
  simp [condition, slot, pair, mulVec, dotProduct, f, restore_update]

theorem condition_slot_ne (j : R) (v : ι → ℂ) (i : Remaining j) (X : Matrix ι ι ℂ)
    (ψ : (R → ι) → ℂ) :
    condition j v (slot i.val X ψ) = slot i X (condition j v ψ) := by
  funext x
  simp only [condition, slot, restore_update_ne, restore_ne, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem condition_sub (j : R) (v w : ι → ℂ) (ψ : (R → ι) → ℂ) :
    condition j (v - w) ψ = condition j v ψ - condition j w ψ := by
  ext
  simp [condition, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem condition_zero (j : R) (ψ : (R → ι) → ℂ) :
    condition j (0 : ι → ℂ) ψ = 0 := by
  ext
  simp [condition]

theorem Alternating.condition_exclusion {ψ : (R → ι) → ℂ} (h : Alternating ψ)
    (j : R) (v w : ι → ℂ) (i : Remaining j) :
    slot i (outer w v) (condition j v ψ) = 0 := by
  rw [← condition_slot_ne]
  funext x
  have hzero := h.exclusion (Ne.symm i.property) (fun _ => 1) w v
  have hz := congrFun hzero (restore j (x i) x)
  simpa only [condition, slot, outer_apply, one_mul, restore_self, restore_update, Pi.zero_apply] using hz

variable [Fintype R]

theorem pair_condition (j : R) (v w : ι → ℂ) (ψ φ : (R → ι) → ℂ) :
    pair (condition j v ψ) (condition j w φ) = pair ψ (slot j (outer v w) φ) := by
  symm
  unfold pair
  rw [← (Equiv.funSplitAt j ι).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ a, conj (ψ (restore j a x)) * slot j (outer v w) φ (restore j a x)) = _
  simp only [condition, slot, outer_apply, restore_self, restore_update, map_sum,
    Finset.sum_mul, map_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [starRingEnd_self_apply]
    ring

theorem remaining_card (j : R) : Fintype.card (Remaining j) + 1 = Fintype.card R := by
  have : Nonempty R := ⟨j⟩
  change Fintype.card {i : R // ¬ i = j} + 1 = _
  rw [Fintype.card_subtype_compl (fun i => i = j), Fintype.card_subtype_eq,
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr this)]

end CoulombDynamics.Fermion
