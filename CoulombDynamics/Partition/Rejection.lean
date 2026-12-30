module

public import CoulombDynamics.Partition.LoadThreshold
public import CoulombDynamics.Partition.Interaction
public import CoulombDynamics.Partition.Coupling

/-!
# Capped propagators and the rejection test

The branch test is equivalent to two integer comparisons. We combine the
load tail with the finite-seed coupling after introducing the cap, so an
incorrect comparison on a boundary cell is already included in the error.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Load

open Finset Real ColorWord
open scoped Matrix Matrix.Norms.L2Operator Classical BigOperators

variable {V Ω ι F : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
  [Fintype ι] [DecidableEq ι] [Field F] [Fintype F]
  {b Q n M slots β : ℕ} [NeZero b] {R T : ℝ} {G : Table V ι}

/-- All comparisons in the test use exact integers. Here `R = N/d`. -/
def tooMany (Q N d m : ℕ) : Prop := N < m * d ∧ 64 * Q * N * d < (m * d - N) ^ 2

theorem tooMany_iff (Q N d m : ℕ) (hd : 0 < d) :
    tooMany Q N d m ↔ cap Q ((N : ℝ) / d) < m := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs : cap Q ((N : ℝ) / d) < m ↔
      √(Q * ((N : ℝ) / d)) < ((m : ℝ) - N / d) / 8 := by
    rw [lt_div_iff₀ (by norm_num), cap]
    constructor <;> intro h <;> linarith
  rw [hs, tooMany]
  by_cases h : N < m * d
  · have hm : (N : ℝ) / d < m := (div_lt_iff₀ hd').mpr (by exact_mod_cast h)
    rw [and_iff_right h, Real.sqrt_lt' (by linarith)]
    have he : 64 * Q * N * d < (m * d - N) ^ 2 ↔
        (64 : ℝ) * Q * N * d < ((m : ℝ) * d - N) ^ 2 := by
      rw [← Nat.cast_mul, ← Nat.cast_sub h.le]
      norm_cast
    rw [he]
    field_simp
    ring_nf
  · have hm : (m : ℝ) ≤ N / d := (le_div_iff₀ hd').mpr (by exact_mod_cast le_of_not_gt h)
    exact iff_of_false (fun hh => h hh.1)
      (not_lt.mpr (le_trans (by linarith) (sqrt_nonneg _)))

def rejected (Q : ℕ) (R : ℝ) (c : V → ZMod b) : Prop :=
  ∃ j, cap Q R < count c j

omit [DecidableEq V] [NeZero b] in
theorem rejected_iff (Q N d : ℕ) (hd : 0 < d) (c : V → ZMod b) :
    rejected Q (N / (d : ℝ)) c ↔ ∃ j, tooMany Q N d (count c j) := by
  simp only [rejected, tooMany_iff _ _ _ _ hd]

omit [DecidableEq V] [NeZero b] in
theorem accepted_fits (hR : 64 * (Q : ℝ) ≤ R) {c : V → ZMod b}
    (hc : ¬rejected Q R c) (j : ZMod b) :
    count c j ≤ ⌊2 * R⌋₊ :=
  cap_fits hR (le_of_not_gt (fun hj => hc ⟨j, hj⟩))

theorem reject_prob {C : Ω → V → ZMod b} (hC : LocalLaw C n)
    (hQ : 0 < Q) (hk : 2 * Q ≤ n) (hb : 64 ≤ b) (hR : 64 * (Q : ℝ) ≤ R)
    (hv : Fintype.card V ≤ cap Q (b * R)) :
    (𝔼 w, if rejected Q R (C w) then (1 : ℝ) else 0) ≤ b * (2 * rate ^ Q) := by
  have hp (w : Ω) : (if rejected Q R (C w) then (1 : ℝ) else 0) ≤
      ∑ j, if cap Q R < count (C w) j then (1 : ℝ) else 0 := by
    split
    · rename_i hr
      obtain ⟨j, hj⟩ := hr
      exact le_trans (le_of_eq (ite_eq_left hj).symm) (single_le_sum
        (f := fun j => if cap Q R < count (C w) j then (1 : ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (mem_univ j))
    · exact sum_nonneg fun _ _ => by split <;> norm_num
  refine (expect_le_expect fun w _ => hp w).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum fun j _ => single_tail hC hQ hk hR (mean_le V hb hv) j).trans_eq ?_
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

/-- Invalid colorings act by the identity. -/
def capped (Q : ℕ) (R : ℝ) (G : Table V ι) (T : ℝ) (c : V → ZMod b) :=
  if rejected Q R c then 1 else colorPath G c T

omit [DecidableEq V] [NeZero b] in
theorem capped_unitary (hg : Smooth G) (Q : ℕ) (R T : ℝ) (c : V → ZMod b) :
    capped Q R G T c ∈ Matrix.unitaryGroup ι ℂ := by
  unfold capped
  split
  · exact one_mem _
  · exact hg.color_unitary c T

theorem capped_error (hg : Smooth G) {C : Ω → V → ZMod b} (hC : LocalLaw C n)
    (hQ : 0 < Q) (hk : 2 * Q ≤ n) (hb : 64 ≤ b) (hR : 64 * (Q : ℝ) ≤ R)
    (hv : Fintype.card V ≤ cap Q (b * R)) (T : ℝ) :
    ‖mean Ω _ (fun w => capped Q R G T (C w)) -
      mean Ω _ (fun w => colorPath G (C w) T)‖ ≤ 4 * b * rate ^ Q := by
  rw [← map_sub]
  refine (norm_mean_le _).trans ?_
  have hp (w : Ω) : ‖capped Q R G T (C w) - colorPath G (C w) T‖ ≤
      2 * (if rejected Q R (C w) then (1 : ℝ) else 0) := by
    by_cases hr : rejected Q R (C w)
    · rw [ite_eq_left hr, mul_one]
      exact (norm_sub_le ..).trans ((add_le_add
        (Frame.unitary_norm_le (capped_unitary hg _ _ _ _))
        (Frame.unitary_norm_le (hg.color_unitary _ _))).trans_eq (by norm_num))
    · simp [capped, hr]
  refine (expect_le_expect fun w _ => hp w).trans ?_
  rw [← mul_expect]
  exact (mul_le_mul_of_nonneg_left (reject_prob hC hQ hk hb hR hv)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

/-- Exact node error with the integer rounding circuit and load rejection. -/
theorem actual_error [NeZero M] (bits : F ≃ Fin M) {z : V → F}
    (hz : Function.Injective z) (hg : Smooth G) (hQ : 0 < Q)
    (hk : 2 * Q ≤ n) (hb : 64 ≤ b) (hR : 64 * (Q : ℝ) ≤ R)
    (hv : Fintype.card V ≤ cap Q (b * R)) (T : ℝ)
    (hs : Fintype.card V ≤ slots) (hβ : b ≤ β)
    (hw : slots * β * 2 ^ (2 * Q) ≤ M) :
    ‖mean (Fin n → F) _ (fun a => capped Q R G T (Seed.actual b bits z a)) -
      mean ((Fin n → F) × (V → Fin b)) _ (fun p => colorPath G (Seed.ideal b bits z p) T)‖ ≤
      2 / 2 ^ (2 * Q) + 4 * b * rate ^ Q := by
  have hn : 0 < n := by omega
  have h₁ := Seed.comparison_small bits z hn hs hβ hw (capped Q R G T (b := b))
    (fun c => Frame.unitary_norm_le (capped_unitary hg _ _ _ c))
  have h₂ := capped_error hg (Seed.ideal_law bits hz hn b) hQ hk hb hR hv T
  have h := (norm_add_le ..).trans (add_le_add h₁ h₂)
  rw [sub_add_sub_cancel] at h
  exact h

end CoulombDynamics.Partition.Load
