module

public import CoulombDynamics.Frame.Rounding

/-!
# Selecting the frame order from the error budget

The estimates are monotone in the allowed register width. Larger dyadic
rounding bit counts or larger common truncation orders remain valid.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

def frameOrder (C L : ℕ) := 32 + 2*C + 2*L

variable {n m N C L q : ℕ} {T t ε Λ : ℝ}

theorem shellCount_le {k : ℕ} (h : (k : ℝ) ≤ 2^L) : shellCount k ≤ L + 1 := by
  have hk : k ≤ 2^L := by exact_mod_cast h
  have hh := Nat.log_mono_right (b := 2) hk
  rw [Nat.log_pow (by decide)] at hh
  exact Nat.add_le_add_right hh _

theorem shellCount_budget (hm : (m : ℝ) ≤ 2^L) : shellCount (2*m) ≤ 2 + L := by
  rw [show 2 + L = L + 1 + 1 by omega]
  apply shellCount_le
  push_cast
  rw [pow_succ']
  gcongr

theorem bandsNeeded_budget (hn : (n : ℝ) ≤ 2^L) (hm : (m : ℝ) ≤ 2^L) :
    bandsNeeded n m ≤ 8 + 3*L := by
  rw [show 8 + 3*L = 7 + 3*L + 1 by omega]
  apply shellCount_le
  push_cast
  rw [show 7 + 3*L = 7 + L + L*2 by omega, pow_add, pow_add, pow_mul]
  gcongr
  norm_num

theorem order_binary (q : ℕ) : (q : ℝ) + 1 ≤ 2^q := by
  exact_mod_cast (show q + 1 ≤ 2^q from Nat.lt_two_pow_self)

theorem labelWidth_binary (q : ℕ) : labelWidth q ≤ 2^(q+1) := by
  rw [labelWidth, pow_succ]
  linarith [order_binary q]

theorem chosenScale_binary {d : ℕ} (hN : (N : ℝ) ≤ 2^d)
    (hn : (n : ℝ) ≤ 2^L) (hm : (m : ℝ) ≤ 2^L) (q : ℕ) :
    chosenScale N m (bandsNeeded n m) q ≤ 2^(64+d+4*L+3*q) := by
  have hj : (bandsNeeded n m : ℝ) ≤ 2^(8+3*L) :=
    (nat_le_binary _).trans (pow_le_pow_right₀ (by norm_num) (bandsNeeded_budget hn hm))
  have hs : (shellCount (2*m) : ℝ) ≤ 2^(2+L) :=
    (nat_le_binary _).trans (pow_le_pow_right₀ (by norm_num) (shellCount_budget hm))
  unfold chosenScale errorBase degreeBase bareScale
  have hw := labelWidth_binary q
  have hw₀ : 0 ≤ labelWidth q := by unfold labelWidth; positivity
  have hq := order_binary q
  calc
    _ ≤ (2:ℝ)^14 * 2^d * (2^q * ((2^(q+1))^2 *
        (2^3 * 2^(8+3*L) * (2^10 * 2^(2+L))))) := by
      gcongr <;> norm_num
    _ ≤ _ := by
      simp only [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem truncation_binary {d : ℕ} (hN : (N : ℝ) ≤ 2^d)
    (hn : (n : ℝ) ≤ 2^L) (hm : (m : ℝ) ≤ 2^L)
    (hΛ : Λ ≤ 2^L) (q : ℕ) :
    truncationFactor N Λ (chosenScale N m (bandsNeeded n m) q) ≤
      2^(130+3*d+8*L+6*q) := by
  let f := 129 + 3*d + 8*L + 6*q
  have h₁ : 2 * N * (chosenScale N m (bandsNeeded n m) q)^2 ≤ 2^f := by
    have hd₀ : 0 ≤ chosenScale N m (bandsNeeded n m) q := by
      have h := errorBase_pos m (bandsNeeded_pos n m) q
      unfold chosenScale
      positivity
    have hd := chosenScale_binary hN hn hm q
    calc
      _ ≤ (2:ℝ)^1 * 2^d * (2^(64+d+4*L+3*q))^2 := by gcongr; norm_num
      _ = _ := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        unfold f
        omega
  have h₂ : 208 * (N : ℝ)^3 * Λ ≤ 2^f := by
    calc
      _ ≤ 208 * (N : ℝ)^3 * 2^L := mul_le_mul_of_nonneg_left hΛ (by positivity)
      _ ≤ (2:ℝ)^8 * (2^d)^3 * 2^L := by gcongr; norm_num
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by unfold f; omega)
  rw [show 130+3*d+8*L+6*q = f+1 by unfold f; omega, pow_succ, mul_two]
  exact add_le_add h₁ h₂

theorem truncation_budget (hn : (n : ℝ) ≤ 2^L) (hm : (m : ℝ) ≤ 2^L)
    (ht : 0 ≤ t) (ht' : t ≤ 2^L) (he : 0 < ε) (he' : 1/ε ≤ 2^L)
    (hΛ : Λ ≤ 2^L) (hN : N ≤ (2+3*C)*n) (hq : frameOrder C L ≤ q) :
    t * (truncationFactor N Λ (chosenScale N m (bandsNeeded n m) q) *
      (1 / 16384)^q) ≤ ε/4 := by
  let f := 130+3*(2+3*C+L)+8*L+6*q
  have hf : truncationFactor N Λ (chosenScale N m (bandsNeeded n m) q) ≤ 2^f :=
    truncation_binary (records_binary hn hN) hn hm hΛ q
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf
    (show 0 ≤ (1 / (16384:ℝ))^q by positivity)) ht).trans
  have h : 4*t*2^f*(1/ε) ≤ (16384:ℝ)^q := by
    calc
      _ ≤ (2:ℝ)^2 * 2^L * 2^f * 2^L := by gcongr; norm_num
      _ ≤ _ := by
        rw [show (16384:ℝ) = 2^14 by norm_num, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by unfold f; unfold frameOrder at hq; omega)
  rw [div_pow, one_pow]
  field_simp at h ⊢
  linarith

end CoulombDynamics.Frame
