module

public import CoulombDynamics.Workspace.Borrow.Intervals
public import CoulombDynamics.Partition.Internal

/-!
# Outer extrapolation with finite seeds and overflow rejection

The palette uses spacing 64. The excess cut is the same integer as for
the inner palette. The load parameter is the number of packed records.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Matrix Real
open scoped Matrix.Norms.L2Operator
open CoulombDynamics.Model (Op Config)
open CoulombDynamics.Frame (Label GeneratorTable recordCount runTerms)
open CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord

variable {n m g q Q B b M : ℕ} {σ V K : Type*} {a d T : ℝ}

def outerColors (B Q : ℕ) := peak B 64 (innerCount Q)

def outerStep (B Q : ℕ) := min (radius Q (outerColors B Q) / 64) (step Q)

theorem outer_palette (hQ : 4 ≤ Q) (hB : 64 ≤ B) :
    Palette B 64 (innerCount Q) Q (innerCut Q) (outerColors B Q) :=
  ⟨by omega, le_rfl, by have := innerCount_bounds hQ; omega, le_rfl,
    fun j => Nat.cast_le.mpr (peak_le (by omega) (by omega) j)⟩

theorem outerColors_bounds (hQ : 4 ≤ Q) (hB : 64 ≤ B) :
    B ≤ outerColors B Q ∧ outerColors B Q ≤ 256*B*Q^2 := by
  constructor
  · exact base_le (by omega) (by omega) _
  have hc := innerCount_bounds hQ
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show innerCount Q - 1 ≠ 0 by omega)
  rw [outerColors, peak, hj, colorNode]
  refine (Nat.mul_le_mul_left (B*64) (Nat.pow_le_pow_left (show j+1 ≤ 2*Q by omega) 2)).trans_eq ?_
  ring

theorem outerStep_lower (hQ : 4 ≤ Q) (hB : 64 ≤ B) :
    1 / (393216 * (B : ℝ) * Q^2) ≤ outerStep B Q := by
  have hb := outerColors_bounds hQ hB
  have hb' : (outerColors B Q : ℝ) ≤ 256*B*Q^2 := by exact_mod_cast hb.2
  have hh : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have H : 0 < outerColors B Q := by have := hb.1; omega
  apply le_min
  · rw [radius, div_div, le_div_iff₀ (by norm_num)]
    rw [Real.le_sqrt (by positivity) (by positivity)]
    field_simp
    refine (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 48^2 * 64^2)).trans ?_
    have hp : 1 ≤ (B:ℝ) * (Q:ℝ)^3 := one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ hq)
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (B:ℝ)*Q^2 by positivity),
      (show 0 ≤ (B:ℝ) * Q^2 by positivity)]
  refine le_trans ?_ (step_lower hQ)
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hh) (by positivity)

theorem outer_regime {N : ℕ} (hQ : 4 ≤ Q) (hB : 64 ≤ B) (hq : Q ≤ B)
    (hs : 64 * Q * outerColors B Q ≤ N) (hT : 0 ≤ T) (ht : T ≤ outerStep B Q) :
    Regime (4*N) Q (innerCut Q) (1/256) (outerColors B Q) 16 T := by
  have hb := (outerColors_bounds hQ hB).1
  have hb' : 0 < outerColors B Q := by omega
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hs
  refine ⟨hQ, by positivity, by norm_num, le_rfl, Nat.cast_le.mpr (by omega),
    by norm_num, ?_, ?_, hT, (le_min_iff.mp ht).1⟩
  · have h : 64 * (Q : ℝ) * outerColors B Q ≤ N := by exact_mod_cast hs
    push_cast
    linarith
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
      ← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by unfold innerCut; omega)

variable [Fintype V] [DecidableEq V] [Fintype σ] (P : Packing (Label n σ) V)
  {F : GeneratorTable n m g σ}

theorem Packing.outer_error [NeZero B] [Field K] [Fintype K] [NeZero M]
    (bits : K ≃ Fin M) {z : V → K} (hz : Function.Injective z)
    (h : Packable q T F) (ha : 0 ≤ a) (hd : a+d ≤ T) (hd' : 0 ≤ d)
    (hQ : 4 ≤ Q) (hB : 64 ≤ B) (hq : Q ≤ B)
    (ht : 32*d ≤ outerStep B Q) (hR : 64 * Q * outerColors B Q ≤ Fintype.card V)
    (hw : Seed.requirement (4 * Fintype.card V) (outerColors B Q) Q ≤ M) :
    ‖nodeMatrix B 64 (innerCount Q) Q (q+1) bits z (Fintype.card V) (32*d)
      (P.table (offset F a)) - runTerms F (a+d) * (runTerms F a)ᴴ‖ ≤
      nodeAllowance Q (outerColors B Q) := by
  have hs := (h.shift ha hd).dense
  rw [← P.interval h ha hd]
  exact node_error (outer_palette hQ hB) hB bits hz (P.table_smooth hs)
    (P.table_bounded (ξ := 1/256) hs (by norm_num) (by norm_num)) (by omega)
    (outer_regime hQ hB hq hR (by positivity) ht) (by exact_mod_cast hR)
    (by unfold Load.cap; exact le_add_of_nonneg_right (by positivity)) (by omega) hw

theorem Packing.branch_respects {I : Type} {p : I × Bool ↪ Fin n}
    [NeZero b] [Field K] (bits : K ≃ Fin M) (z : V → K)
    (hp : P.Together p) (h : Packable q T F) (ha : 0 ≤ a) (hd : a+d ≤ T)
    (u : Fin (2 * Q * (q+1)) → K) :
    Respects p (branch Q (q+1) b bits z (Fintype.card V) (32*d) (P.table (offset F a)) u) := by
  unfold branch Load.capped
  split
  · exact Respects.one _
  exact hp.color (h.shift ha hd).exchange (h.shift ha hd).dense _ _

end CoulombDynamics.Workspace.Borrow
