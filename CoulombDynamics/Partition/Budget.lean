module

public import CoulombDynamics.Partition.Geometry
public import CoulombDynamics.Partition.TreeError
public import CoulombDynamics.Execution.Polynomial

/-!
# Polynomial overheads for a variable-width root

The slot multiplier is the actual root width, even when several roots
are executed successively. The logarithmic depth and the error exponent
use the common upper bound on the number of records.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution Real

variable {Q N S d warm : ℕ}

theorem Geometry.window (hQ : 0 < Q) (hS : S ≤ 2 * N) :
    Geometry Q N (treeDepth Q N) 3 S S :=
  ⟨hS, hS.trans_lt (tree_depth_limit hQ), by simp⟩

theorem treeDepth_le (hQ : 0 < Q) (hN : 2 * N ≤ 2 ^ Q) : treeDepth Q N ≤ Q := by
  exact Nat.log_lt_of_lt_pow' hQ.ne' (hN.trans_lt (Nat.pow_lt_pow_left (by omega) hQ.ne'))

theorem tree_power_le (hQ : 0 < Q) (hN : 0 < N) :
    3 ^ (treeDepth Q N + 1) ≤ 18 * N := by
  have h : 3 ^ Nat.log (32 * Q) (2 * N) ≤ 2 * N :=
    (Nat.pow_le_pow_left (show 3 ≤ 32 * Q by omega) _).trans
      (Nat.pow_log_le_self _ (by omega))
  rw [treeDepth, pow_succ, pow_succ]
  omega

theorem Schedule.visits_linear (hQ : 0 < Q) (hN : 0 < N) (hd : d ≤ treeDepth Q N) :
    (build Q d warm S).visits ≤ 9 * N := by
  have h := (visits_le Q d warm S).trans ((Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.succ_le_succ hd)).trans (tree_power_le hQ hN))
  omega

theorem growth_pow_constant (hQ : 0 < Q) (hd : d ≤ Q) :
    Schedule.growth Q ^ d ≤ 729 := by
  have hd' : (d : ℝ) ≤ 1 * Q := by rw [one_mul]; exact_mod_cast hd
  refine (Schedule.growth_pow_le hQ hd').trans ?_
  rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.exp_natCast_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _).trans (by norm_num)

def slotOverhead : Overhead := 19683 * (Overhead.input + 1)

theorem Schedule.volume_linear (hQ : 2 ≤ Q) (hd : d ≤ Q) (hw : warm ≤ 3) :
    (build Q d warm S).volume ≤ S * slotOverhead Q := by
  have hg := growth_pow_constant (by omega) hd
  have hg0 := zero_le_one.trans (Schedule.growth_ge_one Q)
  have hw' : (3 : ℝ) ^ warm ≤ 27 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hw).trans (by norm_num)
  have hd' := Nat.cast_le (α := ℝ) |>.mpr hd
  apply (Nat.cast_le (α := ℝ)).mp
  refine (volume_le hQ d warm S).trans ?_
  calc
    _ ≤ ((Q : ℝ) + 1) * (27 * 729 * S) := by gcongr
    _ = _ := by change _ = ((S * (19683 * (Q + 1)) : ℕ) : ℝ); push_cast; ring

def stepError (p : Overhead) : Overhead := 90 + 18 * p

def localBound (N Q : ℕ) (p : Overhead) : ℝ :=
  10 * N * exp (-(Q : ℝ) / 4) + 2 * N * ((p Q : ℝ) * exp (-(Q : ℝ) / 4))

theorem Schedule.error_quadratic (hQ : 0 < Q) (hN : 0 < N) (hd : d ≤ treeDepth Q N)
    (p : Overhead) :
    ((build Q d warm S).visits : ℝ) * localBound N Q p ≤
      (stepError p Q : ℝ) * (N : ℝ) ^ 2 * exp (-(Q : ℝ) / 4) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (visits_linear (S := S) (warm := warm) hQ hN hd)
  exact (mul_le_mul_of_nonneg_right h (show 0 ≤ localBound N Q p by unfold localBound; positivity)).trans
    (le_of_eq (by unfold localBound; change _ = ((90 + 18 * p Q : ℕ) : ℝ) * _ * _; push_cast; ring))

variable {W : Type} [DecidableEq W]

theorem TreeCode.compile_resources (C : TreeCode W) (hQ : 2 ≤ Q) (hN : 2 * N ≤ 2 ^ Q)
    (g t : Overhead) (S : ℕ)
    (hg : C.gateRate [] (Schedule.build Q (treeDepth Q N) 3 S) ≤ g Q)
    (ht : C.depthRate [] (Schedule.build Q (treeDepth Q N) 3 S) ≤ t Q) :
    let A := Schedule.build Q (treeDepth Q N) 3 S
    let F := C.compile [] A
    F.gates.length ≤ S * (slotOverhead * g) Q ∧
    RunsIn F.gates F.depth ∧
    F.depth ≤ 3 ^ (treeDepth Q N + 1) * t Q ∧
    A.stackSlots ≤ S * (Overhead.input + 1) Q := by
  let A := Schedule.build Q (treeDepth Q N) 3 S
  have hd := treeDepth_le (by omega) hN
  have hv := Schedule.volume_linear (S := S) hQ hd (le_refl 3)
  have hw : A.visits ≤ 3 ^ (treeDepth Q N + 1) := by
    have h : 2 * A.visits + 1 ≤ 3 ^ (treeDepth Q N + 1) := Schedule.visits_le ..
    omega
  have h := C.compile_counts [] A hg ht
  refine ⟨h.1.trans ?_, (C.compile [] A).runs, h.2.trans (Nat.mul_le_mul_right _ hw),
    (Schedule.stackSlots_le _ _ _ _).trans ?_⟩
  · rw [Overhead.times_eval, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hv
  · rw [Nat.mul_comm S]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hd)

theorem TreeCode.compile_quadratic [Fintype W] (C : TreeCode W) (D : Path → Schedule → Interface W)
    (hQ : 0 < Q) (hN : 0 < N) (p : Overhead) (S : ℕ)
    (h : C.aligned D [] (Schedule.build Q (treeDepth Q N) 3 S))
    (he : C.largestResidual D [] (Schedule.build Q (treeDepth Q N) 3 S) ≤ localBound N Q p) :
    let A := Schedule.build Q (treeDepth Q N) 3 S
    (D [] A).error (C.compile [] A) ≤ (stepError p Q : ℝ) * (N : ℝ) ^ 2 * exp (-(Q : ℝ) / 4) :=
  (C.compile_error_le D [] _ h he).trans (Schedule.error_quadratic hQ hN le_rfl p)

end CoulombDynamics.Partition
