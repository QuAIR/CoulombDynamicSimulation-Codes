module

public import CoulombDynamics.Workspace.Free
public import CoulombDynamics.Frame.Sample

/-!
# Kinetic rotations generated from bounded scalar answers
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Free

open Execution Model CoulombDynamics.Frame Matrix

open scoped Matrix.Norms.L2Operator

variable {n m g b L : ℕ} {W : Type} {p : Parameters} {t T ε : ℝ}

def code (a : DyadicSample b t) (f : DyadicSample b (physicalPrefactor p)) : ℤ :=
  -a.code * max 0 (f.code-1)

theorem code_eq (a : DyadicSample b t) (f : DyadicSample b (physicalPrefactor p)) :
    gridValue (b+b) (code a f) = -gridValue b a.code * f.down := by
  rw [DyadicSample.down_code, code, gridValue, gridValue, gridValue, pow_add,
    Int.cast_mul, Int.cast_neg]
  ring

theorem code_error (a : DyadicSample b t) (f : DyadicSample b (physicalPrefactor p))
    (ht : |t| ≤ T) :
    |gridValue (b+b) (code a f) - factor p t| ≤ (32+2*T) * unitError b := by
  rw [code_eq]
  have hf := f.le (prefactor_nonnegative p)
  have h₁ : |(t-gridValue b a.code)*f.down| ≤ unitError b * 32 := by
    rw [abs_mul, abs_of_nonneg f.nonneg]
    exact mul_le_mul a.close (hf.trans (prefactor_le p)) f.nonneg (unitError_pos _).le
  have h₂ : |t*(physicalPrefactor p - f.down)| ≤ T * (2 * unitError b) := by
    rw [abs_mul]
    exact mul_le_mul ht (f.abs_error (prefactor_nonnegative p)) (abs_nonneg _) ((abs_nonneg _).trans ht)
  have he : -gridValue b a.code * f.down - factor p t =
      (t-gridValue b a.code)*f.down + t*(physicalPrefactor p - f.down) := by
    unfold factor physicalPrefactor
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem code_size (a : DyadicSample b t) (f : DyadicSample b (physicalPrefactor p))
    (ht : 1+|t| ≤ (2:ℝ)^L) : (code a f).natAbs ≤ 2^(L+b+b+5) := by
  have h₁ : |gridValue b a.code| ≤ (2:ℝ)^L := by
    have he : unitError b ≤ 1 := by
      unfold unitError
      rw [div_le_iff₀ (by positivity), one_mul]
      exact one_le_pow₀ (by norm_num)
    have h' := abs_sub_abs_le_abs_sub (gridValue b a.code) t
    rw [abs_sub_comm] at h'
    linarith [a.close]
  have h₂ := (f.le (prefactor_nonnegative p)).trans (prefactor_le p)
  have hu : |gridValue (b+b) (code a f)| ≤ (2:ℝ)^L * 32 := by
    rw [code_eq, abs_mul, abs_neg, abs_of_nonneg f.nonneg]
    exact mul_le_mul h₁ h₂ f.nonneg (by positivity)
  rw [gridValue, abs_div, abs_of_pos (by positivity : (0:ℝ)<2^(b+b)),
    div_le_iff₀ (by positivity)] at hu
  have hc : |(code a f:ℝ)| ≤ (2:ℝ)^(L+b+b+5) := by
    refine hu.trans_eq ?_
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  have hi : |code a f| ≤ ((2^(L+b+b+5) : ℕ) : ℤ) := by exact_mod_cast hc
  rw [← Int.natCast_natAbs] at hi
  exact_mod_cast hi

theorem matrix_kinetic (κ t : ℝ) :
    (matrix (-t*κ) : Op n m g) = evolve (Frame.kinetic (energy κ)) t := by
  rw [matrix, evolve_kinetic]
  congr 1
  funext x
  rw [cis, energy, weight]
  congr 1
  push_cast
  ring

theorem kinetic_clean [Fintype W] [DecidableEq W] (n g : ℕ) (hm : 1 ≤ m) (κ t : ℝ) :
    Clean (legal n m g W) (fun _ => True) (Code.compile (circuit n g W hm (-t*κ)))
      (evolve (Frame.kinetic (energy κ)) t) 0 := by
  rw [← matrix_kinetic]
  exact circuit_clean _ _ _ _

theorem matrix_error (a : DyadicSample b t) (f : DyadicSample b (physicalPrefactor p))
    (ht : |t| ≤ T) :
    ‖(matrix (gridValue (b+b) (code a f)) : Op n m g) - free p t‖ ≤
      (32+2*T) * unitError b * (n * (3 * (m:ℝ)^2)) := by
  have hT := (abs_nonneg _).trans ht
  rw [← matrix_factor]
  apply diagonal_cis_bound (by unfold unitError; positivity)
  intro x
  rw [← sub_mul, abs_mul, abs_of_nonneg (weight_nonneg x)]
  exact mul_le_mul (code_error a f ht) (weight_le x) (weight_nonneg x)
    (by unfold unitError; positivity)

theorem precision (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 0 ≤ T) (he : 0 < ε) (he' : ε ≤ 1)
    (hb : budgetLog n m T ε + 7 ≤ b) :
    (32+2*T) * unitError b * (n * (3 * (m:ℝ)^2)) ≤ ε := by
  have h := (div_le_iff₀ he).mp (size_le hn hm ht he he')
  have h₁ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb
  rw [pow_add] at h₁
  unfold unitError
  rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2^7 * (n * (m:ℝ)^2 * (1+T)) := by
      have h₂ : 32+2*T ≤ (32:ℝ)*(1+T) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (n:ℝ)*m^2)]
    _ ≤ 2^7 * (2^budgetLog n m T ε * ε) := by gcongr
    _ ≤ ε * 2^b := by nlinarith [mul_le_mul_of_nonneg_right h₁ he.le]

theorem rounded_clean [Fintype W] [DecidableEq W] (g : ℕ)
    (a : DyadicSample b t) (f : DyadicSample b (physicalPrefactor p))
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : |t| ≤ T) (he : 0 < ε) (he' : ε ≤ 1)
    (hb : budgetLog n m T ε + 7 ≤ b) :
    Clean (legal n m g W) (fun _ => True)
      (Code.compile (circuit n g W hm (gridValue (b+b) (code a f)))) (free p t) ε := by
  apply ((circuit_clean n g hm _).replace (matrix_error a f ht)).weaken
  rw [zero_add]
  exact precision hn hm ((abs_nonneg _).trans ht) he he' hb

theorem axisCost_le (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 0 ≤ T) (he : 0 < ε) (he' : ε ≤ 1)
    (hL : budgetLog n m T ε ≤ L) :
    axisCost m ≤ (L+2)^2 + (L+2) + 4 := by
  have h : (m:ℝ) ≤ (2:ℝ)^L := (scale_bounds hn hm ht he he').2.1.trans
    (pow_le_pow_right₀ (by norm_num) hL)
  have ha : m ≤ 2^L := by exact_mod_cast h
  have hc : Nat.clog 2 (2*m+1) ≤ L+2 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]
    omega
  unfold axisCost
  gcongr

end CoulombDynamics.Workspace.Free
