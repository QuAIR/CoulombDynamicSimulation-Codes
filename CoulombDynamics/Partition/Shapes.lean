module

public import CoulombDynamics.Partition.Survival
public import CoulombDynamics.Partition.Unordered
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single component with prescribed edge sizes

This count does not impose connectivity. The component only has to use
at most as many records as its number of free row coordinates. Each choice
of its record set and its unordered edges encodes at most one word.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Real
open scoped Classical BigOperators

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {slots t u l a : ℕ} {ξ β L : ℝ}

def envelope (slots : ℕ) (ξ : ℝ) (e : Edge V) :=
  ((slots : ℝ)⁻¹) ^ (e.val.card - 1) * ξ ^ (e.val.card - 2)

def componentValue (slots : ℕ) (ξ β L : ℝ) (e : I → Edge V) :=
  β * (L * β) ^ excess e univ * ∏ i, envelope slots ξ (e i)

def valid (e : I → Edge V) : Prop :=
  (∀ i, 2 ≤ (e i).val.card) ∧ (sites e univ).card ≤ rowSize e univ

def piece (slots : ℕ) (ξ β L : ℝ) (e : I → Edge V) :=
  if 2 ≤ Fintype.card I ∧ valid e then componentValue slots ξ β L e else 0

omit [Fintype V] [DecidableEq V] in
theorem envelope_nonneg (slots : ℕ) (hξ : 0 ≤ ξ) (e : Edge V) :
    0 ≤ envelope slots ξ e := by unfold envelope; positivity

omit [Fintype V] [DecidableEq I] in
theorem piece_nonneg (slots : ℕ) (hξ : 0 ≤ ξ) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (e : I → Edge V) : 0 ≤ piece slots ξ β L e := by
  unfold piece
  split
  · unfold componentValue
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => envelope_nonneg _ hξ _)
  · exact le_rfl

/-- Choose the used records, then a subset of prescribed size for every position. -/
theorem shape_count (d : I → ℕ) (s : Finset (I → Edge V))
    (hs : Fintype.card V ≤ slots)
    (hv : ∀ e ∈ s, ∀ i, (e i).val.card = d i + 2)
    (hu : ∀ e ∈ s, (sites e univ).card = u) :
    s.card ≤ slots.choose u * ∏ i, u.choose (d i + 2) := by
  let subsets (L : Finset V) : Finset (I → Finset V) :=
    Fintype.piFinset (fun i => L.powersetCard (d i + 2))
  let choices : Finset (Σ _ : Finset V, I → Finset V) :=
    (univ.powersetCard u).sigma subsets
  let encode (e : I → Edge V) : Σ _ : Finset V, I → Finset V :=
    ⟨sites e univ, fun i => (e i).val⟩
  have hm : Set.MapsTo encode s choices := by
    intro e he
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hu e he⟩,
      Fintype.mem_piFinset.mpr fun i => mem_powersetCard.mpr
        ⟨fun v h => mem_biUnion.mpr ⟨i, mem_univ _, h⟩, hv e he i⟩⟩
  have hi : Function.Injective encode := by
    intro e e' h
    have he : (fun i => (e i).val) = fun i => (e' i).val :=
      congrArg (fun p : Σ _ : Finset V, I → Finset V => p.2) h
    exact funext fun i => Subtype.ext (congrFun he i)
  refine (card_le_card_of_injOn _ hm hi.injOn).trans ?_
  rw [show choices = (univ.powersetCard u).sigma subsets from rfl, card_sigma]
  have hcard (L : Finset V) (hL : L ∈ univ.powersetCard u) :
      (subsets L).card = ∏ i, u.choose (d i + 2) := by
    simp only [subsets, Fintype.card_piFinset, card_powersetCard, (mem_powersetCard.mp hL).2]
  rw [sum_const_nat hcard, card_powersetCard, card_univ]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose u hs)

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem shape_rows (e : I → Edge V) (d : I → ℕ)
    (hv : ∀ i, (e i).val.card = d i + 2) : rowSize e univ = Fintype.card I + ∑ i, d i := by
  have h (i : I) : (e i).val.card - 1 = d i + 1 := by rw [hv]; omega
  simp only [rowSize, h, sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ, add_comm]

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem shape_envelope (slots : ℕ) (ξ : ℝ) (e : I → Edge V) (d : I → ℕ)
    (hv : ∀ i, (e i).val.card = d i + 2) :
    ∏ i, envelope slots ξ (e i) =
      ((slots : ℝ)⁻¹) ^ (Fintype.card I + ∑ i, d i) * ξ ^ ∑ i, d i := by
  rw [← shape_rows e d hv]
  simp only [envelope, prod_mul_distrib, prod_pow_eq_pow_sum, rowSize, hv,
    Nat.add_sub_cancel]

omit [Fintype V] [DecidableEq I] in
theorem shape_value (slots : ℕ) (ξ β L : ℝ) (e : I → Edge V) (d : I → ℕ)
    (hv : ∀ i, (e i).val.card = d i + 2) (ht : Fintype.card I = t)
    (ha : ∑ i, d i = a) (hu : (sites e univ).card = u) (hl : u + l = t + a) :
    componentValue slots ξ β L e =
      β * (L * β) ^ l * (((slots : ℝ)⁻¹) ^ (u + l) * ξ ^ a) := by
  rw [componentValue, shape_envelope slots ξ e d hv, excess, shape_rows e d hv,
    ht, ha, hu, ← hl, Nat.add_sub_cancel_left]

/-- Cancellation of the ambient width, leaving precisely a geometric excess factor. -/
theorem shape_sum (d : I → ℕ) (s : Finset (I → Edge V))
    (hs : Fintype.card V ≤ slots) (hpos : 0 < slots)
    (hξ : 0 ≤ ξ) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (ht : 0 < t) (ht' : Fintype.card I = t) (ha : ∑ i, d i = a) (hl : u + l = t + a)
    (hv : ∀ e ∈ s, ∀ i, (e i).val.card = d i + 2)
    (hu : ∀ e ∈ s, (sites e univ).card = u) :
    (∑ e ∈ s, componentValue slots ξ β L e) ≤ β * (exp 1 * t) ^ t *
      (t * L * β / (slots : ℝ)) ^ l * ∏ i, (2 * exp 1 ^ 3 * ξ) ^ d i := by
  rw [sum_congr rfl (fun e he => shape_value slots ξ β L e d (hv e he) ht' ha (hu e he) hl),
    sum_const, nsmul_eq_mul]
  have hcard := Nat.cast_le (α := ℝ) |>.mpr (shape_count d s hs hv hu)
  rw [Nat.cast_mul, Nat.cast_prod] at hcard
  refine (mul_le_mul_of_nonneg_right
    (hcard.trans (unordered_bound slots d ht ht' ha hl)) (by positivity)).trans_eq ?_
  rw [prod_pow_eq_pow_sum, ha, pow_add, div_pow]
  have hs0 : (slots : ℝ) ≠ 0 := by positivity
  rw [inv_pow, inv_pow]
  field_simp
  ring

end CoulombDynamics.Partition.ColorWord
