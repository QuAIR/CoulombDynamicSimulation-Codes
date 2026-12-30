module

public import CoulombDynamics.Partition.Rank

/-!
# Surviving centered words

A nonzero conserved flow must use at least two distinct records in each
occurrence. Each such record is incident to at least one more occurrence of
the same component. Double-counting these incidences controls both the
number of components and the excess in each one separately.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset
open scoped Classical

variable {I V : Type*} (e : I → Edge V) (S : Finset I)

def excess [DecidableEq V] : ℕ := rowSize e S - (sites e S).card

def incidence [DecidableEq V] (v : V) : Finset I := S.filter (fun i => v ∈ (e i).val)

variable [DecidableEq V]

/-- Structural condition on a surviving centered word. -/
def recurrent : Prop := ∀ i ∈ S,
  2 ≤ ((e i).val.filter (fun v => 2 ≤ (incidence e S v).card)).card

theorem incidence_pos {v : V} (hv : v ∈ sites e S) : 0 < (incidence e S v).card := by
  obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hv
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hv⟩⟩

theorem incidence_part {q : Class e S} {i : I} (hi : i ∈ part e S q)
    {v : V} (hv : v ∈ (e i).val) : incidence e (part e S q) v = incidence e S v := by
  obtain ⟨his, he⟩ := mem_filter.mp hi
  ext j
  simp only [incidence, part, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1,
    (key_mem e S h.1 h.2).symm.trans ((key_mem e S his hv).trans he)⟩, h.2⟩⟩

theorem recurrent_part (h : recurrent e S) (q : Class e S) :
    recurrent e (part e S q) := by
  intro i hi
  refine (h i (part_subset e S q hi)).trans (card_le_card ?_)
  intro v hv
  obtain ⟨hv, hrep⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv, by rw [incidence_part e S hi hv]; exact hrep⟩

theorem recurrent_size (h : recurrent e S) {i : I} (hi : i ∈ S) :
    2 ≤ (e i).val.card := (h i hi).trans (card_filter_le _ _)

theorem recurrent_card (h : recurrent e S) (hs : S.Nonempty) : 2 ≤ S.card := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨v, hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h i hi))
  exact (mem_filter.mp hv).2.trans (card_filter_le _ _)

theorem components_le (h : recurrent e S) : (components e S).card ≤ S.card / 2 := by
  have ht : ∑ q ∈ components e S, (part e S q).card = S.card :=
    (card_eq_sum_card_image (label e S) S).symm
  have hsum := sum_le_sum (s := components e S) (fun q hq =>
    recurrent_card e _ (recurrent_part e S h q) (part_nonempty e S hq))
  rw [sum_const, smul_eq_mul, ht] at hsum
  omega

/-- Incidence double count with a general nonnegative integer weight. -/
theorem incidence_sum (f : V → ℕ) :
    (∑ v ∈ sites e S, (incidence e S v).card * f v) =
      ∑ i ∈ S, ∑ v ∈ (e i).val, f v := by
  simp_rw [← Nat.nsmul_eq_mul, ← sum_const, incidence, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  have h : (sites e S).filter (fun v => v ∈ (e i).val) = (e i).val := by
    ext v
    exact mem_filter.trans ⟨fun h => h.2, fun hv => ⟨mem_biUnion.mpr ⟨i, hi, hv⟩, hv⟩⟩
  rw [h]

omit [DecidableEq V] in
theorem sum_size : ∑ i ∈ S, (e i).val.card = rowSize e S + S.card := by
  rw [rowSize, card_eq_sum_ones S, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => (Nat.sub_add_cancel (card_pos.mpr (e i).property)).symm

theorem recurrent_sites_le (h : recurrent e S) : (sites e S).card ≤ rowSize e S := by
  have hsum := incidence_sum e S (fun _ => 1)
  simp only [mul_one, sum_const, smul_eq_mul, sum_size] at hsum
  let count (v : V) := if 2 ≤ (incidence e S v).card then 1 else 0
  have h1 : ∑ v ∈ sites e S, (incidence e S v).card * count v ≥ S.card * 2 := by
    rw [incidence_sum, ← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    simpa only [count, ← sum_filter, sum_const, smul_eq_mul, mul_one] using h i hi
  have h2 : ∀ v ∈ sites e S, (incidence e S v).card * count v + 2 ≤
      (incidence e S v).card * 2 := by
    intro v hv
    have := incidence_pos e S hv
    unfold count
    split <;> omega
  have h3 := sum_le_sum h2
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_mul, hsum] at h3
  omega

theorem recurrent_cycles (h : recurrent e S) :
    cycles e S = excess e S + (components e S).card := by
  have := recurrent_sites_le e S h
  unfold cycles excess
  omega

theorem recurrent_excess (h : recurrent e S) :
    ∑ q ∈ components e S, excess e (part e S q) = excess e S := by
  have ht : ∑ q ∈ components e S, rowSize e (part e S q) = rowSize e S :=
    sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem (label e S) hi) _
  have he : ∀ q ∈ components e S, excess e (part e S q) + (sites e (part e S q)).card =
      rowSize e (part e S q) := fun q _ =>
    Nat.sub_add_cancel (recurrent_sites_le e _ (recurrent_part e S h q))
  have hs := sum_congr (s₁ := components e S) rfl he
  rw [sum_add_distrib, sites_card_parts, ht] at hs
  unfold excess
  unfold excess at hs
  omega

/-- Any nonzero summand in a zero sum needs a second nonzero summand. -/
theorem second_term {A B : Type*} [Fintype A] [AddCommMonoid B] (f : A → B)
    (hz : ∑ a, f a = 0) {i : A} (hi : f i ≠ 0) :
    ∃ j, i ≠ j ∧ f j ≠ 0 := by
  by_contra! h
  exact hi ((sum_eq_single_of_mem i (mem_univ _) (fun j _ hji => h j hji.symm)).symm.trans hz)

variable [Fintype I] [DecidableEq I] [Fintype V] {b : ℕ} [NeZero b]

theorem repeated_of_charge (r : Assignment e b) (hr : r ∈ flows e S true b)
    {i : I} (hi : i ∈ S) {v : V} (hv : (e i).charge (r i) v ≠ 0) :
    v ∈ (e i).val ∧ 2 ≤ (incidence e S v).card := by
  rw [mem_flows] at hr
  obtain ⟨j, hne, hj⟩ := second_term (fun k => (e k).charge (r k) v)
    (congrFun hr.2 v) hv
  have hi' : v ∈ (e i).val := Classical.byContradiction fun h => hv ((e i).charge_off _ h)
  have hj' : v ∈ (e j).val := Classical.byContradiction fun h => hj ((e j).charge_off _ h)
  have hjs : j ∈ S := by
    by_contra h
    have h0 : r j = 0 := by simpa [allowed, h] using hr.1 j
    exact hj (by simp [h0])
  exact ⟨hi', one_lt_card.mpr ⟨i, mem_filter.mpr ⟨hi, hi'⟩, j,
    mem_filter.mpr ⟨hjs, hj'⟩, hne⟩⟩

theorem recurrent_of_ne (h : moment e S true b ≠ 0) : recurrent e S := by
  rw [moment_eq_flows, Nat.cast_ne_zero] at h
  obtain ⟨r, hr⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  intro i hi
  have hri : r i ≠ 0 := by simpa [allowed, hi] using ((mem_flows ..).mp hr).1 i
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hri
  have hv : (e i).charge (r i) x.val ≠ 0 := by rw [Edge.charge_rest]; exact hx
  obtain ⟨y, hne, hy⟩ := second_term _ ((e i).charge_sum (r i)) hv
  exact one_lt_card.mpr ⟨x.val, mem_filter.mpr (repeated_of_charge e S r hr hi hv), y,
    mem_filter.mpr (repeated_of_charge e S r hr hi hy), hne⟩

/-- Low excess and short length suffice for exact cancellation, including
words for which some or all of the centered moments vanish. -/
theorem cancel_low {B A K q r : ℕ} (hb : 2 ≤ B) (ha : 2 ≤ A) (hs : S.Nonempty)
    (hk : (q - 1) / 2 + r ≤ K) (hS : S.card < q) (hr : excess e S < r) :
    (∑ j ∈ range K, weight B A K j *
      (letI := node_ne_zero hb ha j; moment e S true (colorNode B A j))) = 0 := by
  by_cases h : recurrent e S
  · refine cancel e S hb ha hs ?_
    rw [recurrent_cycles e S h]
    have := components_le e S h
    omega
  · refine sum_eq_zero fun j _ => ?_
    let := node_ne_zero hb ha j
    have hz : moment e S true (colorNode B A j) = 0 :=
      Classical.byContradiction fun hne => h (recurrent_of_ne e S hne)
    exact mul_eq_zero_of_right _ hz

end CoulombDynamics.Partition.ColorWord
