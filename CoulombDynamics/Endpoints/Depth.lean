module

public import CoulombDynamics.Endpoints.Compiler

/-!
# Parallel depth of the full-table construction
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Real
variable {C n L : ℕ}

theorem size_log (K : ℕ) (hK : 1 ≤ K) (hn : 1 ≤ n) :
    log (2*((K*n:ℕ):ℝ)) ≤ ((K:ℝ)+1) * log (2*n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (K:ℝ) ≤ (2*n:ℝ)^K :=
    (nat_le_binary K).trans (pow_le_pow_left₀ (by norm_num) (by linarith) K)
  have h₂ : 2*((K*n:ℕ):ℝ) ≤ (2*n:ℝ)^(K+1) := by
    rw [pow_succ,Nat.cast_mul]
    convert mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2*(n:ℝ)) using 1
    ring
  apply (Real.log_le_log (by positivity) h₂).trans_eq
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one]

theorem ratio_log (K : ℕ) (hK : 1 ≤ K) (hn : 1 ≤ n) (hL : 4 ≤ L) :
    logb (32*L) (2*((K*n:ℕ):ℝ)) ≤ ((K:ℝ)+1) * (log (2*n) / log L) := by
  have hl : (4:ℝ) ≤ L := by exact_mod_cast hL
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.logb,← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg (by positivity) (log_nonneg (by linarith)))
    (size_log K hK hn) (Real.log_pos (by linarith))
    (Real.log_le_log (by positivity) (by linarith))

def depthFactor (C n L : ℕ) : ℝ :=
  9 * Real.exp (Real.log 3 * ((↑(2+3*C:ℕ):ℝ)+1) *
    (Real.log (2*n) / Real.log L))

theorem levels_bound (C : ℕ) (hn : 1 ≤ n) (hL : 4 ≤ L) :
    (Mode.full.levels C n L:ℝ) ≤ depthFactor C n L := by
  let K := 2+3*C
  have hk : 1 ≤ K := by unfold K; omega
  change ((3^(Partition.treeDepth L (K*n)+1):ℕ):ℝ) ≤ _
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ (3:ℝ) ^ (1+logb (32*L) (2*((K*n:ℕ):ℝ))+1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr; exact Partition.tree_depth_real _ _)
    _ ≤ (3:ℝ) ^ (1+((K:ℝ)+1) * (log (2*n) / log L)+1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr; exact ratio_log K hk hn hL)
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_add (by norm_num : (0:ℝ)<3),
        Real.rpow_one,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
      unfold depthFactor
      rw [← mul_assoc (log 3)]
      unfold K
      ring

theorem parallel_depth {m g : ℕ} {r : Overhead} {p : Parameters} {T ε : ℝ}
    (h : AllInputs .full g C r) (hi : Instance p n m C T ε) :
    let j := budgetLog n m T ε
    AtDepth (Labelled (n:=n) (m:=m) (g:=g)) (lab p T) (3*ε/4) (n*r j)
      (gateBound (r j) n m p T)
      ⌊(r j:ℝ) * budget n m p T * depthFactor C n j⌋₊ := by
  refine (h.table hi).mono le_rfl le_rfl le_rfl (Nat.floor_mono ?_)
  simp only [Mode.total,show Mode.full.scans n = 1 from rfl,Nat.cast_one,mul_one]
  exact mul_le_mul_of_nonneg_left (levels_bound C hi.electrons (budgetLog_min _ _ _ _))
    (mul_nonneg (by positivity) (zero_le_one.trans (budget_ge _ _ _ hi.time)))

end CoulombDynamics.FinalTime
