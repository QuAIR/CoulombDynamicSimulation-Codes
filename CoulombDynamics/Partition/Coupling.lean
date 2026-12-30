module

public import CoulombDynamics.Partition.PolynomialSeed

/-!
# Coupling integer rounding to exact uniform colors

A color boundary can affect at most one input cell. The comparison applies
to an arbitrary contraction of the entire coloring, including any rejection
or capacity test. No independence of those tests is needed.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Seed

open Finset ColorWord
open scoped Classical BigOperators

variable {M b k Q : ℕ} [NeZero b]

def unstable (b : ℕ) [NeZero b] (x : Fin M) : Prop :=
  ∃ u : Fin b, digit x u ≠ digit x (0 : Fin b)

theorem digit_mono (x : Fin M) (u : Fin b) : (digit x (0 : Fin b)).val ≤ (digit x u).val := by
  rw [digit_val, digit_val]
  exact Nat.div_le_div_right (by simp)

theorem digit_strict {x : Fin M} (h : unstable b x) :
    ∃ u : Fin b, (digit x (0 : Fin b)).val < (digit x u).val := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, lt_of_le_of_ne (digit_mono x u) (fun he => hu (Fin.ext he.symm))⟩

theorem boundary_strict {x y : Fin M} (hx : unstable b x) (hxy : x.val < y.val) :
    (digit x (0 : Fin b)).val < (digit y (0 : Fin b)).val := by
  obtain ⟨u, hu⟩ := digit_strict hx
  refine hu.trans_le ?_
  rw [digit_val, digit_val]
  have he : b * (x.val + 1) ≤ b * y.val := Nat.mul_le_mul_left _ hxy
  rw [Nat.mul_add, Nat.mul_one] at he
  exact Nat.div_le_div_right (by have := u.isLt; omega)

/-- At most `b - 1` cells can change color under the exact comparison law. -/
theorem unstable_card (M b : ℕ) [NeZero b] :
    (univ.filter (unstable b (M := M))).card ≤ b - 1 := by
  rw [← card_range (b - 1)]
  refine card_le_card_of_injOn (fun x => (digit x (0 : Fin b)).val) ?_ ?_
  · intro x hx
    obtain ⟨u, hu⟩ := digit_strict (mem_filter.mp hx).2
    apply mem_range.mpr
    change (digit x (0 : Fin b)).val < b - 1
    have := (digit x u).isLt
    omega
  · intro x hx y hy he
    rcases lt_trichotomy x.val y.val with h | h | h
    · exact ((boundary_strict (mem_filter.mp hx).2 h).ne he).elim
    · exact Fin.ext h
    · exact ((boundary_strict (mem_filter.mp hy).2 h).ne he.symm).elim

def fee (b : ℕ) [NeZero b] (x : Fin M) : ℝ := if unstable b x then 2 else 0

theorem fee_nonneg (b : ℕ) [NeZero b] (x : Fin M) : 0 ≤ fee b x := by
  unfold fee
  split <;> norm_num

theorem mean_fee (M b : ℕ) [NeZero b] :
    (𝔼 x : Fin M, fee b x) ≤ 2 * ((b - 1 : ℕ) : ℝ) / M := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  unfold fee
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (unstable_card M b)) (by norm_num)) (by positivity)

variable {X Y H : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem mean_fst [Nonempty Y] (f : X → H) :
    mean (X × Y) H (fun p => f p.1) = mean X H f := by
  rw [mean_apply, mean_apply, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [← Finset.smul_sum, smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

variable {F V : Type*} [Field F] [Fintype F] [Fintype V] [DecidableEq V]

omit [Fintype F] [DecidableEq V] [NormedSpace ℝ H] in
theorem comparison_pointwise (bits : F ≃ Fin M) (z : V → F)
    (f : (V → ZMod b) → H) (hf : ∀ c, ‖f c‖ ≤ 1)
    (p : (Fin k → F) × (V → Fin b)) :
    ‖f (actual b bits z p.1) - f (ideal b bits z p)‖ ≤
      ∑ v, fee b (bits (evaluate p.1 (z v))) := by
  by_cases h : ∃ v, unstable b (bits (evaluate p.1 (z v)))
  · obtain ⟨v, hv⟩ := h
    refine (norm_sub_le ..).trans ((add_le_add (hf _) (hf _)).trans ?_)
    refine le_trans ?_ (single_le_sum (fun i _ => fee_nonneg b (bits (evaluate p.1 (z i))))
      (mem_univ v))
    norm_num [fee, hv]
  · push Not at h
    have he : actual b bits z p.1 = ideal b bits z p := by
      funext v
      have hv := h v
      unfold unstable at hv
      push Not at hv
      exact congrArg (ZMod.finEquiv b) (hv (p.2 v)).symm
    rw [he, sub_self, norm_zero]
    exact sum_nonneg fun _ _ => fee_nonneg _ _

/-- Finite-field comparison for any contraction of the joint coloring. -/
theorem comparison (bits : F ≃ Fin M) (z : V → F) (hk : 0 < k)
    (f : (V → ZMod b) → H) (hf : ∀ c, ‖f c‖ ≤ 1) :
    ‖mean (Fin k → F) _ (fun a => f (actual b bits z a)) -
      mean ((Fin k → F) × (V → Fin b)) _ (fun p => f (ideal b bits z p))‖ ≤
      2 * Fintype.card V * ((b - 1 : ℕ) : ℝ) / M := by
  rw [← mean_fst (Y := V → Fin b), ← map_sub]
  refine (norm_mean_le _).trans ?_
  refine (expect_le_expect (fun p _ => comparison_pointwise bits z f hf p)).trans ?_
  rw [expect_sum_comm]
  have hu (v : V) : Uniform (fun p : (Fin k → F) × (V → Fin b) =>
      bits (evaluate p.1 (z v))) :=
    (Uniform.equiv bits).comp ((evaluate_single (z v) hk).comp (Uniform.fst _ _))
  refine (sum_le_sum (fun v _ => (hu v (fee b)).trans_le (mean_fee M b))).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- Uniform error before interpolation; in particular this covers capped propagators. -/
theorem comparison_small {slots peak : ℕ} [NeZero M]
    (bits : F ≃ Fin M) (z : V → F) (hk : 0 < k)
    (hs : Fintype.card V ≤ slots) (hb : b ≤ peak)
    (hw : slots * peak * 2 ^ (2 * Q) ≤ M)
    (f : (V → ZMod b) → H) (hf : ∀ c, ‖f c‖ ≤ 1) :
    ‖mean (Fin k → F) _ (fun a => f (actual b bits z a)) -
      mean ((Fin k → F) × (V → Fin b)) _ (fun p => f (ideal b bits z p))‖ ≤
      2 / 2 ^ (2 * Q) := by
  refine (comparison bits z hk f hf).trans ?_
  have hn := (Nat.mul_le_mul_right (2 ^ (2 * Q)) (Nat.mul_le_mul hs
    ((Nat.sub_le b 1).trans hb))).trans hw
  have hnr : (Fintype.card V : ℝ) * ((b - 1 : ℕ) : ℝ) * 2 ^ (2 * Q) ≤ M :=
    by exact_mod_cast hn
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [div_le_div_iff₀ hM (by positivity)]
  linarith

end CoulombDynamics.Partition.Seed
