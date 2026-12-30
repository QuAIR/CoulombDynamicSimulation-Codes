module

public import CoulombDynamics.Partition.Interaction

/-!
# Parameters of color extrapolation

The general choice uses the ceiling of a log ratio. At the internal tree
nodes the penalty is exactly sixteen. Integer arithmetic then suffices for
the number of nodes, the largest palette and the stopping width.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Real Finset
open scoped Matrix.Norms.L2Operator

variable {q Q r B A K slots : ℕ} {ξ β L T H₀ : ℝ}

def logCut (q : ℕ) (L : ℝ) := ⌈q * Real.log 32 / Real.log L⌉₊

def nodeCount (q r : ℕ) := max 2 ((q - 1) / 2 + r)

def peak (B A K : ℕ) := colorNode B A (K - 1)

theorem cut_suffices (q : ℕ) (hL : 1 < L) : (32 : ℝ) ^ q ≤ L ^ logCut q L := by
  have hL' := zero_lt_one.trans hL
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  exact (div_le_iff₀ (Real.log_pos hL)).mp (Nat.le_ceil _)

/-- Derive the entire parameter regime from the numerical hypotheses in the lemma. -/
theorem general_regime (hq : 4 ≤ q) (hH : 8 * q ≤ H₀) (hL : L = H₀ / (4 * q))
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hb : q ≤ β) (hslots : β ≤ slots / H₀)
    (hT : 0 ≤ T) (ht : T ≤ √((q : ℝ) / β) / 3072) :
    Regime slots q (logCut q L) ξ β L T := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hH' : 0 < H₀ := by linarith
  have hpos : 0 < (slots : ℝ) :=
    (mul_pos (hq'.trans_le hb) hH').trans_le ((le_div_iff₀ hH').mp hslots)
  have hp : 1 < L := by rw [hL, lt_div_iff₀ (by positivity)]; linarith
  refine ⟨hq, Nat.cast_pos.mp hpos, hξ, hξ', hb, hp.le, ?_, cut_suffices q hp, hT, ?_⟩
  · rw [hL, mul_div_cancel₀ _ (by positivity : 4 * (q : ℝ) ≠ 0), mul_comm]
    exact (le_div_iff₀ hH').mp hslots
  · unfold radius
    linarith

theorem colorNode_mono (hb : 2 ≤ B) (ha : 2 ≤ A) : StrictMono (colorNode B A) := by
  intro i j hij
  exact Nat.cast_lt (α := ℝ) |>.mp (node_strict hb ha hij)

theorem peak_le (hb : 2 ≤ B) (ha : 2 ≤ A) (j : Fin K) :
    colorNode B A j.val ≤ peak B A K :=
  (colorNode_mono hb ha).monotone (by have := j.isLt; omega)

theorem base_le (hb : 2 ≤ B) (ha : 2 ≤ A) (j : ℕ) : B ≤ colorNode B A j :=
  (colorNode_mono hb ha).monotone (Nat.zero_le j)

theorem general_palette (hb : 2 ≤ B) (ha : 64 ≤ A) (q r : ℕ) :
    Palette B A (nodeCount q r) q r (peak B A (nodeCount q r)) :=
  ⟨hb, ha, by unfold nodeCount; omega, le_max_right _ _,
    fun j => Nat.cast_le.mpr (peak_le hb (by omega) j)⟩

/-- The integer excess cut and palette size in the recursive scheme. -/
def innerCut (Q : ℕ) : ℕ := (5 * Q + 3) / 4

def innerCount (Q : ℕ) : ℕ := (Q - 1) / 2 + innerCut Q

def maxColors (Q : ℕ) : ℕ := peak (32 * Q) (64 * Q) (innerCount Q)

def leafWidth (Q : ℕ) : ℕ := 128 * Q * maxColors Q

def step (Q : ℕ) : ℝ := radius Q (maxColors Q) / 64

theorem innerCount_bounds (hQ : 4 ≤ Q) : Q + 1 ≤ innerCount Q ∧ innerCount Q ≤ 2 * Q := by
  unfold innerCount innerCut
  omega

theorem inner_palette (hQ : 4 ≤ Q) :
    Palette (32 * Q) (64 * Q) (innerCount Q) Q (innerCut Q) (maxColors Q) := by
  have he : innerCount Q = nodeCount Q (innerCut Q) := by
    have := (innerCount_bounds hQ).1
    unfold nodeCount
    exact (max_eq_right (by change 2 ≤ innerCount Q; omega)).symm
  unfold maxColors
  rw [he]
  exact general_palette (by omega) (by omega) _ _

theorem maxColors_ge (hQ : 4 ≤ Q) : 32 * Q ≤ maxColors Q :=
  base_le (by omega) (by omega) _

theorem maxColors_eq (hQ : 4 ≤ Q) :
    maxColors Q = 2048 * Q ^ 2 * (innerCount Q - 1) ^ 2 := by
  have hc := (innerCount_bounds hQ).1
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show innerCount Q - 1 ≠ 0 by omega)
  rw [maxColors, peak, hj, colorNode, Nat.succ_eq_add_one]
  ring

theorem maxColors_bounds (hQ : 4 ≤ Q) :
    2048 * Q ^ 4 ≤ maxColors Q ∧ maxColors Q ≤ 8192 * Q ^ 4 := by
  have hc := innerCount_bounds hQ
  rw [maxColors_eq hQ]
  constructor
  · calc
      _ = 2048 * Q ^ 2 * Q ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · calc
      _ ≤ 2048 * Q ^ 2 * (2 * Q) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring

theorem leafWidth_bound (hQ : 4 ≤ Q) : leafWidth Q ≤ 2 ^ 20 * Q ^ 5 := by
  refine (Nat.mul_le_mul_left (128 * Q) (maxColors_bounds hQ).2).trans_eq ?_
  ring

theorem step_pos (hQ : 4 ≤ Q) : 0 < step Q := by
  have hb := maxColors_ge hQ
  exact div_pos (radius_pos (by omega) (by exact_mod_cast (show 0 < maxColors Q by omega)))
    (by norm_num)

theorem step_eq (Q : ℕ) : step Q = √((Q : ℝ) / maxColors Q) / 3072 := by
  unfold step radius
  ring

/-- A conservative polynomial bound on the reciprocal step for integer schedules. -/
theorem step_lower (hQ : 4 ≤ Q) : 1 / (393216 * (Q : ℝ) ^ 2) ≤ step Q := by
  have hb := maxColors_ge hQ
  have hQ' : 1 ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQ0 : 0 < (Q : ℝ) := by linarith
  have hb0 : 0 < (maxColors Q : ℝ) := by exact_mod_cast (show 0 < maxColors Q by omega)
  have hb' : (maxColors Q : ℝ) ≤ 8192 * (Q : ℝ) ^ 4 := by exact_mod_cast (maxColors_bounds hQ).2
  rw [step_eq, le_div_iff₀ (by norm_num), Real.le_sqrt (by positivity) (by positivity)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hQ' (pow_nonneg hQ0.le 4)]

theorem inner_regime (hQ : 4 ≤ Q) (hs : 64 * Q * maxColors Q ≤ slots)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hT : 0 ≤ T) (ht : T ≤ step Q) :
    Regime slots Q (innerCut Q) ξ (maxColors Q) 16 T := by
  have hb := maxColors_ge hQ
  have hb' : 0 < maxColors Q := by omega
  refine ⟨hQ, (by exact lt_of_lt_of_le (by positivity) hs), hξ, hξ',
    Nat.cast_le.mpr (by omega), by norm_num, ?_, ?_, hT, ht⟩
  · have h : 64 * (Q : ℝ) * maxColors Q ≤ slots := by exact_mod_cast hs
    linarith
  · rw [show (32 : ℝ) = 2 ^ 5 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
      ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by unfold innerCut; omega)

end CoulombDynamics.Partition.ColorWord
