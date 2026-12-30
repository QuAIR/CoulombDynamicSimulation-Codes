module

public import CoulombDynamics.Leaf.Rates

/-!
# Logarithmic grid precision for all three generators

The kinetic factor in the bare clock can include the reciprocal of a
small dyadic sample. Its bit width is charged once in the mesh exponent.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.FinalTime

namespace Rates

variable {m n q w b H : ℕ}

theorem successor_le {w H : ℕ} (h : (w:ℝ) ≤ 2^H) :
    (w:ℝ)+1 ≤ 2^(H+1) := by
  rw [pow_succ]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=H)]

theorem rate_binary (z : FinalTime.Stage) (hm : (m : ℝ) ≤ 2^H)
    (hq : 1 ≤ q) (hH : q ≤ H) (hw : (w:ℝ) ≤ 2^H) :
    rate z w m q ≤ 2^(24+5*H) := by
  have h₁ := successor_le hw
  have h₂ : (H:ℝ)+2 ≤ 2^(H+1) := by
    have h := order_binary (H+1)
    push_cast at h
    linarith
  apply (rate_le z hm hq hH w).trans
  rw [show 24+5*H = 19+(H+1)+(H+1)*4 by omega, pow_add, pow_add, pow_mul]
  gcongr

theorem maxGap_le (hn : (n:ℝ) ≤ 2^H) (hm : (m:ℝ) ≤ 2^H) :
    maximalGap n m ≤ 2^(7+3*H) := by
  unfold maximalGap
  rw [show 7+3*H = 7+H+H*2 by omega, pow_add, pow_add, pow_mul]
  gcongr
  norm_num

def speedBits (H : ℕ) := 31+9*H

theorem speed_le (z : FinalTime.Stage) (hn : (n:ℝ) ≤ 2^H) (hm : (m:ℝ) ≤ 2^H)
    (hq : 1 ≤ q) (hH : q ≤ H) (hw : (w:ℝ) ≤ 2^H) (hb : b ≤ H) :
    speed z w n m q b ≤ 2^speedBits H := by
  have hr := rate_binary z hm hq hH hw
  have hg := maxGap_le hn hm
  cases z with
  | bare =>
    rw [speed, show speedBits H = H + (7+3*H) + (24+5*H) by unfold speedBits; omega,
      pow_add, pow_add]
    have h₁ := (groupCost_pos (mass_pos .bare m hq) w q).le
    have h₂ : 0 ≤ maximalGap n m := by unfold maximalGap; positivity
    exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) hb) hg h₂
      (by positivity)) hr h₁ (by positivity)
  | central =>
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 7+3*H+(24+5*H) ≤ speedBits H by unfold speedBits; omega))
    rw [pow_add]
    exact mul_le_mul hg hr (groupCost_pos (mass_pos .central m hq) w q).le (by positivity)
  | rotation =>
    have hq' : (q:ℝ) ≤ 2^H := (nat_le_binary _).trans (pow_le_pow_right₀ (by norm_num) hH)
    have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
    have h₂ : groupCost w q 1 ≤ rate .rotation w m q := by
      simp only [rate,groupCost,levelCost,mass]
      gcongr
      linarith
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show H*2+(24+5*H) ≤ speedBits H by unfold speedBits; omega))
    rw [pow_add, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hq' _) (h₂.trans hr)
      (groupCost_pos zero_lt_one w q).le (by positivity)

end Rates
end CoulombDynamics.Leaf
