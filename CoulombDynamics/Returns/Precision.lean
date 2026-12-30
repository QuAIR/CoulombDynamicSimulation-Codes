module

public import CoulombDynamics.Returns.Construction
public import CoulombDynamics.Execution.Implementation
public import CoulombDynamics.Workspace.FreePrecision

/-!
# Shared precision and workspace for many outputs
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

variable {n m K L : ℕ} {T ε h δ : ℝ}

def outputLog (n m : ℕ) (T ε : ℝ) (K : ℕ) : ℕ :=
  budgetLog n m T ε + Nat.clog 2 K + 2

theorem log_mono (n m : ℕ) (ht : 0 ≤ h) (ht' : h ≤ T)
    {ε' : ℝ} (he : 0 < ε) (he' : ε ≤ ε') :
    budgetLog n m h ε' ≤ budgetLog n m T ε := by
  refine budgetLog_le.mpr ⟨budgetLog_min _ _ _ _,?_⟩
  apply le_trans _ (logSize_bound _ _ _ _)
  have hT := ht.trans ht'
  unfold logSize
  gcongr

theorem outputLog_sufficient (n m : ℕ) (ht : 0 ≤ T) (he : 0 < ε) (hk : 1 ≤ K) :
    budgetLog n m T (ε / K / 3) ≤ outputLog n m T ε K := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hk'' : (K:ℝ) ≤ (2:ℝ)^Nat.clog 2 K := by
    exact_mod_cast Nat.le_pow_clog (b:=2) (by decide) K
  have hh : 0 < (K:ℝ) := by positivity
  have hj := logSize_bound n m T ε
  unfold outputLog
  refine budgetLog_le.mpr ⟨(budgetLog_min n m T ε).trans (by omega),?_⟩
  have hlo : 4 ≤ logSize n m T ε := by
    unfold logSize
    exact le_add_of_nonneg_right (by positivity)
  have heq : logSize n m T (ε / K / 3) = 4 + 3 * K * (logSize n m T ε - 4) := by
    unfold logSize
    field_simp
    ring
  rw [heq, pow_add, pow_add]
  calc
    _ ≤ logSize n m T ε * K * 2^2 := by nlinarith
    _ ≤ _ := by
      have : 0 ≤ logSize n m T ε := by linarith
      gcongr

theorem per_cut (hk : 1 ≤ K) (he : 0 < ε) (he' : ε < 1/2) :
    0 < ε / K ∧ ε / K < 1/2 := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  exact ⟨by positivity,(div_le_self he.le hk').trans_lt he'⟩

def overhead (r : Overhead) : Overhead :=
  let w := Overhead.add .input (.const 2)
  .add r (.mul (.const 6) (.add (.add (.power w 2) w) (.const 4)))

@[simp] theorem overhead_apply (r : Overhead) (L : ℕ) :
    overhead r L = r L + 6*((L+2)^2 + (L+2) + 4) := by
  simp [overhead]

theorem overhead_dominates (r : Overhead) (L : ℕ) : r L ≤ overhead r L := by
  simp [overhead_apply]

theorem gate_free_allowance (r : Overhead) (P : Parameters)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 0 ≤ T) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hL : budgetLog n m T δ ≤ L) (hh : 0 ≤ h) :
    gateBound (r L) n m P h + 2*(n*3*Workspace.Free.axisCost m : ℕ) ≤
      gateBound (overhead r L) n m P h := by
  have ha := Workspace.Free.axisCost_le hn hm ht hd hd' hL
  have hx : (Workspace.Free.axisCost m:ℝ) ≤ ((L:ℝ)+2)^2 + (L+2) + 4 := by exact_mod_cast ha
  have hr := rate_nonneg n m P
  rw [overhead_apply, gateBound, gateBound]
  push_cast
  have hh' : 1 ≤ 1+h*rate n m P := by exact le_add_of_nonneg_right (by positivity)
  have hc := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (n:ℝ))
  have hz := mul_le_mul_of_nonneg_left hh'
    (by positivity : 0 ≤ (n:ℝ) * (((L:ℝ)+2)^2 + (L+2) + 4))
  linarith

end CoulombDynamics.Returns
