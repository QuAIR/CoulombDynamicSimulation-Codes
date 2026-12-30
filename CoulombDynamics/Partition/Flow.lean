module

public import CoulombDynamics.Partition.Color
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Color moments count flows

The type of occurrence indices distinguishes repeated copies of a support.
The active subset allows inclusion-exclusion without changing the ambient
assignment type. Flow rows outside the subset are constrained to zero.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset
open scoped Classical BigOperators

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {b : ℕ} [NeZero b]

/-- Use `true` for the centered weight, and `false` for the scaled indicator. -/
def factor (center : Bool) (e : Edge V) (c : V → ZMod b) : ℝ :=
  if center then e.centered c else e.scaled c

def moment (e : I → Edge V) (S : Finset I) (center : Bool) (b : ℕ) [NeZero b] : ℝ :=
  𝔼 c : V → ZMod b, ∏ i ∈ S, factor center (e i) c

abbrev Assignment (e : I → Edge V) (b : ℕ) := ∀ i, (e i).Row b

def allowed (e : I → Edge V) (S : Finset I) (center : Bool) (i : I) (r : (e i).Row b) : Prop :=
  if i ∈ S then (center = true → r ≠ 0) else r = 0

/-- Net charge at every record. -/
def net (e : I → Edge V) (r : Assignment e b) (v : V) : ZMod b :=
  ∑ i, (e i).charge (r i) v

def flows (e : I → Edge V) (S : Finset I) (center : Bool) (b : ℕ) [NeZero b] :
    Finset (Assignment e b) :=
  univ.filter fun r => (∀ i, allowed e S center i (r i)) ∧ net e r = 0

theorem mem_flows (e : I → Edge V) (S : Finset I) (center : Bool) (r : Assignment e b) :
    r ∈ flows e S center b ↔ (∀ i, allowed e S center i (r i)) ∧ net e r = 0 := by
  simp [flows]

omit [Fintype I] in
theorem expand_edge (e : I → Edge V) (S : Finset I) (center : Bool) (c : V → ZMod b) (i : I) :
    (if i ∈ S then (factor center (e i) c : ℂ) else 1) =
      ∑ r : (e i).Row b, if allowed e S center i r then
        ZMod.stdAddChar (∑ v, (e i).charge r v * c v) else 0 := by
  by_cases hi : i ∈ S
  · cases center
    · simpa [allowed, hi, factor] using (e i).scaled_fourier c
    · simpa [allowed, hi, factor] using (e i).centered_fourier c
  · simp [hi, allowed]

theorem combine_rows (e : I → Edge V) (S : Finset I) (center : Bool)
    (c : V → ZMod b) (r : Assignment e b) :
    (∏ i, if allowed e S center i (r i) then
      ZMod.stdAddChar (∑ v, (e i).charge (r i) v * c v) else 0) =
      if ∀ i, allowed e S center i (r i) then
        ZMod.stdAddChar (∑ v, net e r v * c v) else 0 := by
  split
  · rename_i h
    simp only [h, ite_true, net, sum_mul]
    rw [sum_comm, character_sum]
  · rename_i h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem expand_word (e : I → Edge V) (S : Finset I) (center : Bool) (c : V → ZMod b) :
    (∏ i ∈ S, (factor center (e i) c : ℂ)) =
      ∑ r : Assignment e b, if ∀ i, allowed e S center i (r i) then
        ZMod.stdAddChar (∑ v, net e r v * c v) else 0 := by
  rw [← prod_ite_mem_eq]
  simp_rw [expand_edge e S center c]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun r _ => combine_rows e S center c r

theorem flow_contribution (e : I → Edge V) (S : Finset I) (center : Bool)
    (r : Assignment e b) :
    (∑ c : V → ZMod b, if ∀ i, allowed e S center i (r i) then
      ZMod.stdAddChar (∑ v, net e r v * c v) else 0) =
      if r ∈ flows e S center b then (b : ℂ) ^ Fintype.card V else 0 := by
  by_cases h : ∀ i, allowed e S center i (r i)
  · have hiff : r ∈ flows e S center b ↔ net e r = 0 := (mem_flows e S center r).trans
      ⟨fun hh => hh.2, fun hr => ⟨h, hr⟩⟩
    simp only [ite_eq_left h, hiff]
    exact fourier_orthogonality (net e r)
  · simp [h, mem_flows]

/-- Exact cyclic flow counting identity for every positive palette size. -/
theorem moment_eq_flows (e : I → Edge V) (S : Finset I) (center : Bool) (b : ℕ) [NeZero b] :
    moment e S center b = (flows e S center b).card := by
  apply Complex.ofReal_injective
  rw [moment, Fintype.expect_eq_sum_div_card, Fintype.card_fun, ZMod.card,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, Nat.cast_pow, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod, expand_word]
  rw [sum_comm]
  simp_rw [flow_contribution]
  rw [← Finset.sum_filter, show univ.filter (· ∈ flows e S center b) =
    flows e S center b by ext; simp, sum_const, nsmul_eq_mul]
  have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  field_simp

theorem moment_nonneg (e : I → Edge V) (S : Finset I) (center : Bool) (b : ℕ) [NeZero b] :
    0 ≤ moment e S center b := by rw [moment_eq_flows]; positivity

theorem flows_mono (e : I → Edge V) {S T : Finset I} (hst : S ⊆ T)
    (center : Bool) (b : ℕ) [NeZero b] : flows e S center b ⊆ flows e T false b := by
  intro r hr
  rw [mem_flows] at hr ⊢
  refine ⟨fun i => ?_, hr.2⟩
  by_cases h : i ∈ T
  · simp [allowed, h]
  · have hi : i ∉ S := fun hs => h (hst hs)
    simpa [allowed, h, hi] using hr.1 i

theorem moment_le_uncentered (e : I → Edge V) {S T : Finset I} (hst : S ⊆ T)
    (center : Bool) (b : ℕ) [NeZero b] : moment e S center b ≤ moment e T false b := by
  rw [moment_eq_flows, moment_eq_flows]
  exact Nat.cast_le.mpr (card_le_card (flows_mono e hst center b))

/-- The zero flow furnishes a lower bound for every unrestricted count. -/
theorem one_le_uncentered (e : I → Edge V) (S : Finset I) (b : ℕ) [NeZero b] :
    1 ≤ moment e S false b := by
  rw [moment_eq_flows]
  have h : (0 : Assignment e b) ∈ flows e S false b := by
    rw [mem_flows]
    constructor
    · intro i
      by_cases hi : i ∈ S <;> simp [allowed, hi]
    · funext v
      simp [net]
  exact_mod_cast Finset.card_pos.mpr ⟨_, h⟩

end CoulombDynamics.Partition.ColorWord
