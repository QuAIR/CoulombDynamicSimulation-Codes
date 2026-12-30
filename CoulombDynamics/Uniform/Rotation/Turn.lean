module

public import CoulombDynamics.Uniform.Rotation.Controlled

/-!
# Finite phase words, including negative and multiple-turn angles
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open Workspace CoulombDynamics.Frame
open scoped Matrix.Norms.L2Operator

def ticks (b : ℕ) (j : ℤ) : Fin (2^b) where
  val := (j % (2:ℤ)^b).toNat
  isLt := by
    have h := Int.emod_lt_of_pos j (by positivity : (0:ℤ) < 2^b)
    have hn : (0:ℤ) ≤ j % 2^b := Int.emod_nonneg _ (by positivity)
    exact_mod_cast (show ((j % 2^b).toNat:ℤ) < 2^b by rw [Int.toNat_of_nonneg hn]; exact h)

def angle {b : ℕ} (v : Fin (2^b)) := 2 * Real.pi * gridValue b v.val

theorem ticks_angle (b : ℕ) (j : ℤ) :
    2 * Real.pi * gridValue b j =
      angle (ticks b j) + 2 * Real.pi * (↑(j / (2:ℤ)^b):ℝ) := by
  have h : (((ticks b j).val:ℤ) + (2:ℤ)^b * (j / 2^b) : ℤ) = j := by
    simp only [ticks,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (2:ℤ)^b ≠ 0))]
    exact Int.emod_add_mul_ediv j _
  have ha := congrArg (fun x : ℤ => (x:ℝ)) h
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at ha
  unfold angle gridValue
  rw [← ha]
  field_simp

theorem ticks_cis (b : ℕ) (j : ℤ) :
    cis (angle (ticks b j)) = cis (2 * Real.pi * gridValue b j) := by
  rw [ticks_angle,cis_add]
  have h : ∀ n : ℤ, cis (2 * Real.pi * n) = 1 := by
    intro n
    rw [cis]
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I n using 2
    ring
  rw [h,mul_one]

abbrev Reading (b : ℕ) (θ : ℝ) := DyadicSample (b+4) (θ/(2 * Real.pi))

theorem phase_error {b : ℕ} {θ : ℝ} (v : Reading b θ) :
    |2 * Real.pi * gridValue (b+4) v.code - θ| ≤ unitError (b+1) := by
  have hh : 2 * Real.pi * gridValue (b+4) v.code - θ =
      2 * Real.pi * (gridValue (b+4) v.code - θ/(2*Real.pi)) := by
    field_simp
  rw [hh,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),abs_sub_comm]
  have hπ : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  refine (mul_le_mul hπ v.close (abs_nonneg _) (by norm_num)).trans_eq ?_
  rw [unitError,unitError,pow_add,pow_add]
  field_simp
  norm_num

end CoulombDynamics.Uniform.Rotation
