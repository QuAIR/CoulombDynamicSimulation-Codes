module

public import CoulombDynamics.Partition.Restriction

/-!
# Recursive load and envelope invariants

The integer width of a group is the floor of twice its nominal size.
When the palette has size `b`, flooring before division by `b` gives exactly
the same physical width as flooring afterwards.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Matrix
open scoped Matrix.Norms.L2Operator Classical BigOperators

variable {V ι : Type*} [Fintype ι] [DecidableEq ι]
  {b n slots Q P : ℕ} {ξ T R : ℝ} {G : Table V ι}

theorem Bounded.child (h : Bounded slots P ξ T G) (hξ : 0 ≤ ξ)
    (c : V → ZMod b) (j : ZMod b) (hb : 0 < b) (hn : 0 < n)
    (hs : b * n ≤ slots) :
    Bounded n P ξ T (ColorWord.child G c j) := by
  have hs' : 0 < slots := lt_of_lt_of_le (by positivity) hs
  have hd : (b : ℝ) * (slots : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_inv_comm₀ (by positivity) (by positivity)]
    rw [inv_div, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hs
  refine ⟨fun e => (h.continuous (liftEdge c j e)).const_smul ((b : ℝ) ^ (e.val.card - 1)),
    ?_, ?_⟩
  · intro e t ht
    rw [ColorWord.child, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (h.norm _ t ht) (by positivity)).trans ?_
    rw [envelope, envelope, liftEdge_card, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd _) (by positivity)
  · intro e t ht he
    rw [← liftEdge_card c j e]
    exact h.size _ t ht (fun h0 => he (by simp [ColorWord.child, h0]))

theorem child_slots (R : ℝ) (b : ℕ) : ⌊2 * (R / b)⌋₊ = ⌊2 * R⌋₊ / b := by
  rw [← mul_div_assoc, Nat.floor_div_natCast]

theorem child_slots_le (R : ℝ) (b : ℕ) : b * ⌊2 * (R / b)⌋₊ ≤ ⌊2 * R⌋₊ := by
  rw [child_slots]
  exact Nat.mul_div_le _ _

theorem child_total_slots [NeZero b] (R : ℝ) :
    ∑ _j : ZMod b, ⌊2 * (R / b)⌋₊ ≤ ⌊2 * R⌋₊ := by
  rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
  exact child_slots_le R b

theorem slots_pos (hQ : 0 < Q) (hR : 64 * (Q : ℝ) ≤ R) : 0 < ⌊2 * R⌋₊ := by
  have hq : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  exact Nat.le_floor (by push_cast; linarith)

theorem leaf_slots (h0 : 0 ≤ R) (hR : R < 64 * (Q : ℝ) * maxColors Q) : ⌊2 * R⌋₊ < leafWidth Q := by
  rw [Nat.floor_lt (by positivity)]
  unfold leafWidth
  push_cast
  linarith

variable [Fintype V]

/-- Conditions that have to survive an accepted recursive call. -/
structure Admissible (Q P : ℕ) (R ξ T : ℝ) (G : Table V ι) : Prop where
  smooth : Smooth G
  separated : Separated G
  bounded : Bounded ⌊2 * R⌋₊ P ξ T G
  scale : 64 * (Q : ℝ) ≤ R
  load : Fintype.card V ≤ Load.cap Q R

theorem Admissible.fits (h : Admissible Q P R ξ T G) : Fintype.card V ≤ ⌊2 * R⌋₊ :=
  Load.cap_fits h.scale h.load

theorem Admissible.descend (h : Admissible Q P R ξ T G) (hξ : 0 ≤ ξ)
    (hQ : 0 < Q) (hs : 64 * Q * maxColors Q ≤ R)
    (c : V → ZMod b) (hb : 0 < b) (hb' : b ≤ maxColors Q)
    (hc : ¬Load.rejected Q (R / b) c) (j : ZMod b) :
    Admissible Q P (R / b) ξ T (child G c j) := by
  have hm := child_scale hQ hb hb' hs
  refine ⟨h.smooth.child c j, h.separated.child c j,
    h.bounded.child hξ c j hb (slots_pos hQ hm) (child_slots_le R b), hm, ?_⟩
  rw [fiber_card]
  exact le_of_not_gt fun hj => hc ⟨j, hj⟩

theorem Admissible.factor [NeZero b] (h : Admissible Q P R ξ T G)
    (c : V → ZMod b) :
    Load.capped Q (R / b) G T c =
      if Load.rejected Q (R / b) c then 1
      else (univ.toList.map (fun j => path (child G c j) T)).prod := by
  rw [Load.capped, colorPath_factor h.smooth h.separated]

end CoulombDynamics.Partition.ColorWord
