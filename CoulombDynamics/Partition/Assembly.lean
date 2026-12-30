module

public import CoulombDynamics.Partition.ComponentBound
public import CoulombDynamics.Partition.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From components to words

Each surviving word with `m` components gives exactly `m!` distinct labelings
of those components. Allowing independent choices of record sets in distinct
groups can only enlarge the sum. The all-empty case is included.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset
open scoped Classical Nat

variable {I J V : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] {slots b m : ℕ} {ξ β L : ℝ}

/-- Pull a word back to the fibers of a labeling. -/
def splitWord (g : I → J) : (I → Edge V) ≃ (∀ j, Fiber g j → Edge V) where
  toFun e _ i := e i.val
  invFun f i := f (g i) ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext j i
    obtain ⟨i, rfl⟩ := i
    rfl

def grouped (slots : ℕ) (ξ β L : ℝ) (e : I → Edge V) (g : I → J) : ℝ :=
  ∏ j, piece slots ξ β L (splitWord g e j)

omit [Fintype V] [DecidableEq I] in
theorem grouped_nonneg (slots : ℕ) (hξ : 0 ≤ ξ) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (e : I → Edge V) (g : I → J) : 0 ≤ grouped slots ξ β L e g :=
  prod_nonneg fun _ _ => piece_nonneg _ hξ hβ hL _

/-- For a fixed labeling, independent group choices factor completely. -/
theorem grouped_sum (g : I → J)
    (hs : Fintype.card V ≤ slots) (hpos : 0 < slots)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hscale : Fintype.card I * L * β / (slots : ℝ) ≤ 1 / 2) :
    ∑ e : I → Edge V, grouped slots ξ β L e g ≤ ∏ j, blockBound β (sizes g j) := by
  have he : (∑ e : I → Edge V, grouped slots ξ β L e g) =
      ∑ f : ∀ j, Fiber g j → Edge V, ∏ j, piece slots ξ β L (f j) :=
    Fintype.sum_equiv (splitWord g) _ _ (fun _ => rfl)
  rw [he, ← Fintype.prod_sum (fun _ f => piece slots ξ β L f)]
  refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => piece_nonneg _ hξ hβ hL _) ?_
  intro j _
  refine sum_piece hs hpos hξ hξ' hβ hL (le_trans ?_ hscale)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size_le g j)) hL) hβ) (by positivity)

omit [Fintype V] [DecidableEq I] [Fintype J] in
theorem piece_on_fiber (slots : ℕ) (ξ β L : ℝ) (e : I → Edge V) (g : I → J)
    (j : J) (S : Finset I) (hS : ∀ i, i ∈ S ↔ g i = j)
    (hne : S.Nonempty) (hr : recurrent e S) :
    piece slots ξ β L (splitWord g e j) =
      β * (L * β) ^ excess e S * ∏ i ∈ S, envelope slots ξ (e i) := by
  have hcard : Fintype.card (Fiber g j) = S.card := by
    rw [Fintype.card_subtype, show univ.filter (fun i => g i = j) = S by ext; simp [hS]]
  have hu : sites (splitWord g e j) univ = sites e S := by
    ext v
    simp only [sites, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.val, (hS _).mpr i.property, hi⟩
    · rintro ⟨i, hi, hv⟩
      exact ⟨⟨i, (hS _).mp hi⟩, hv⟩
  have hw : rowSize (splitWord g e j) univ = rowSize e S :=
    (Finset.sum_subtype S hS (fun i => (e i).val.card - 1)).symm
  have hv : valid (splitWord g e j) :=
    ⟨fun i => recurrent_size e S hr ((hS _).mpr i.property),
      by rw [hu, hw]; exact recurrent_sites_le e S hr⟩
  have ht : 2 ≤ Fintype.card (Fiber g j) := hcard.symm ▸ recurrent_card e S hr hne
  rw [piece, ite_eq_left (And.intro ht hv), componentValue, excess, hw, hu]
  exact congrArg (_ * ·) (Finset.prod_subtype S hS (fun i => envelope slots ξ (e i))).symm

/-- Component names as elements of the finite set of used quotient classes. -/
abbrev Names (e : I → Edge V) := ↥(components e univ)

def name (e : I → Edge V) (i : I) : Names e :=
  ⟨label e univ i, mem_image_of_mem _ (mem_univ i)⟩

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem name_surjective (e : I → Edge V) : Function.Surjective (name e) := by
  intro q
  obtain ⟨i, _, hi⟩ := mem_image.mp q.property
  exact ⟨i, Subtype.ext hi⟩

def labeling (e : I → Edge V) (p : Names e ≃ J) (i : I) : J := p (name e i)

omit [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem labeling_injective (e : I → Edge V) : Function.Injective (labeling (J := J) e) := by
  intro p p' h
  ext q
  obtain ⟨i, rfl⟩ := name_surjective e q
  exact congrFun h i

def majorant (slots : ℕ) (ξ β L : ℝ) (e : I → Edge V) : ℝ :=
  β ^ (components e univ).card * (L * β) ^ excess e univ * ∏ i, envelope slots ξ (e i)

omit [Fintype V] [DecidableEq I] in
theorem grouped_labeling (slots : ℕ) (ξ β L : ℝ) (e : I → Edge V)
    (hr : recurrent e univ) (p : Names e ≃ J) :
    grouped slots ξ β L e (labeling e p) = majorant slots ξ β L e := by
  let Z (q : Class e univ) := β * (L * β) ^ excess e (part e univ q) *
    ∏ i ∈ part e univ q, envelope slots ξ (e i)
  have he : grouped slots ξ β L e (labeling e p) = ∏ q : Names e, Z q.val := by
    refine Fintype.prod_equiv p.symm _ _ fun j => ?_
    refine piece_on_fiber _ _ _ _ _ _ _ _ ?_ (part_nonempty e _ (p.symm j).property)
      (recurrent_part e _ hr _)
    intro i
    have h : label e univ i = (p.symm j).val ↔ name e i = p.symm j :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [part, mem_filter, mem_univ, true_and, h, labeling, Equiv.eq_symm_apply]
  have hprod : (∏ q ∈ components e univ, ∏ i ∈ part e univ q, envelope slots ξ (e i)) =
      ∏ i, envelope slots ξ (e i) :=
    prod_fiberwise_of_maps_to (fun _ => mem_image_of_mem (label e univ)) _
  rw [he, prod_coe_sort]
  unfold Z
  rw [prod_mul_distrib, prod_mul_distrib, hprod, prod_const,
    prod_pow_eq_pow_sum, recurrent_excess e univ hr, majorant]

def weighted (slots : ℕ) (ξ L : ℝ) (b : ℕ) [NeZero b] (e : I → Edge V) : ℝ :=
  moment e univ true b * L ^ excess e univ * ∏ i, envelope slots ξ (e i)

omit [DecidableEq I] in
theorem weighted_nonneg (slots : ℕ) (hξ : 0 ≤ ξ) (hL : 0 ≤ L)
    (b : ℕ) [NeZero b] (e : I → Edge V) : 0 ≤ weighted slots ξ L b e :=
  mul_nonneg (mul_nonneg (moment_nonneg ..) (pow_nonneg hL _))
    (prod_nonneg fun _ _ => envelope_nonneg slots hξ _)

theorem weighted_le (slots : ℕ) (hξ : 0 ≤ ξ) (hL : 0 ≤ L) [NeZero b]
    (hb : b ≤ β) (e : I → Edge V) (hr : recurrent e univ) :
    weighted slots ξ L b e ≤ majorant slots ξ β L e := by
  have hm := (moment_le e univ b).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hb _)
  rw [recurrent_cycles e univ hr, pow_add] at hm
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (pow_nonneg hL _))
    (prod_nonneg fun _ _ => envelope_nonneg slots hξ (e _))).trans_eq ?_
  unfold majorant
  rw [mul_pow]
  ring

/-- A labeled expansion of the partition sum with its symmetry factor. -/
theorem ordered_expansion (slots : ℕ) (hξ : 0 ≤ ξ) (hL : 0 ≤ L) [NeZero b]
    (hb : b ≤ β) (e : I → Edge V) :
    weighted slots ξ L b e ≤ ∑ m ∈ range (Fintype.card I + 1),
      (∑ g : I → Fin m, grouped slots ξ β L e g) / m ! := by
  have hβ : 0 ≤ β := (Nat.cast_nonneg b).trans hb
  have hnn (m : ℕ) : 0 ≤ (∑ g : I → Fin m, grouped slots ξ β L e g) / m ! :=
    div_nonneg (sum_nonneg fun _ _ => grouped_nonneg _ hξ hβ hL _ _) (by positivity)
  by_cases hr : recurrent e univ
  · let m := (components e univ).card
    have hm : m ∈ range (Fintype.card I + 1) := mem_range.mpr
      (Nat.lt_succ_of_le (card_image_le.trans_eq card_univ))
    refine (weighted_le slots hξ hL hb e hr).trans (le_trans ?_ (single_le_sum
      (fun j _ => hnn j) hm))
    rw [le_div_iff₀ (by positivity)]
    let T := (univ : Finset (Names e ≃ Fin m)).image (labeling e)
    have hT : (∑ g ∈ T, grouped slots ξ β L e g) = majorant slots ξ β L e * m ! := by
      rw [show T = univ.image (labeling (J := Fin m) e) from rfl,
        sum_image (labeling_injective e).injOn]
      simp_rw [grouped_labeling slots ξ β L e hr]
      have hc : Fintype.card (Names e) = m := Fintype.card_coe _
      rw [sum_const, card_univ, Fintype.card_equiv (Fintype.equivFinOfCardEq hc),
        hc, nsmul_eq_mul, mul_comm]
    rw [← hT]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => grouped_nonneg _ hξ hβ hL _ _)
  · have hz : moment e univ true b = 0 :=
      Classical.byContradiction fun h => hr (recurrent_of_ne e _ h)
    rw [weighted, hz, zero_mul, zero_mul]
    exact sum_nonneg fun j _ => hnn j

end CoulombDynamics.Partition.ColorWord
