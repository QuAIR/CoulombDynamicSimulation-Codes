module

public import CoulombDynamics.Endpoints.Assembly
public import CoulombDynamics.Endpoints.Accuracy
public import CoulombDynamics.Partition.Schedule

/-!
# Gate, clock and workspace factors for the three implementations
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead

inductive Mode
  | full
  | borrowed
  | scan
  deriving DecidableEq

namespace Mode

def scans (v : Mode) (n : ℕ) : ℕ := if v = .scan then n else 1
def storage (v : Mode) (n : ℕ) : ℕ := if v = .full then n else 1

/-- The tree depth is needed only for the parallel full table. -/
def levels (v : Mode) (C n Q : ℕ) : ℕ :=
  if v = .full then 3^(Partition.treeDepth Q ((2+3*C)*n)+1) else n

variable {n m g C Q L a b q : ℕ} {T ε : ℝ} {p : Parameters} (v : Mode)

theorem scans_bounds (hn : 1 ≤ n) : 1 ≤ v.scans n ∧ v.scans n ≤ n := by
  unfold scans; split <;> omega

theorem storage_bounds (hn : 1 ≤ n) : 1 ≤ v.storage n ∧ v.storage n ≤ n := by
  unfold storage; split <;> omega

theorem levels_pos (hn : 1 ≤ n) : 1 ≤ v.levels C n Q := by
  unfold levels
  split
  · exact one_le_pow₀ (by decide)
  exact hn

def frequency (r : Overhead) (Q n : ℕ) : ℕ := (r Q + 1) * v.scans n

theorem frequency_pos (r : Overhead) (Q : ℕ) (hn : 1 ≤ n) :
    0 < v.frequency r Q n := Nat.mul_pos (Nat.succ_pos _) (v.scans_bounds hn).1

def frequencyBits (r : Overhead) : Overhead := r+1+input

theorem frequency_binary (r : Overhead) (hn : 1 ≤ n) (h : (n:ℝ) ≤ 2^Q) :
    v.frequency r Q n ≤ 2^frequencyBits r Q := by
  have hh : n ≤ 2^Q := by exact_mod_cast h
  change (r Q+1)*v.scans n ≤ 2^(r Q+1+Q)
  rw [pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le ((v.scans_bounds hn).2.trans hh)

/-- The integer ceiling plus the final partial unit are included. -/
def countRate (C : ℕ) (r : Overhead) : Overhead :=
  (r+1)*normalization C + 2

theorem count_bound {t : ℝ} (r : Overhead) (hn : 1 ≤ n) (ht : 0 ≤ t)
    (hT : 0 ≤ T) (ht' : t ≤ normalization C Q * budget n m p T) :
    (subdivisions (v.frequency r Q n) t : ℝ) ≤
      countRate C r Q * (v.scans n:ℝ) * budget n m p T := by
  refine (subdivisions_budget ht hT ht').trans ?_
  apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one (budget_ge _ _ _ hT))
  have hs : (1:ℝ) ≤ v.scans n := by exact_mod_cast (v.scans_bounds hn).1
  change (((r Q+1)*v.scans n : ℕ):ℝ) * (normalization C Q:ℝ)+2 ≤
    (((r Q+1)*normalization C Q+2:ℕ):ℝ) * v.scans n
  push_cast
  linarith

theorem count_index {t : ℝ} (r : Overhead) (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ 2^L)
    (ht : 0 ≤ t) (hT : 0 ≤ T) (hT' : 1+T ≤ 2^L)
    (ht' : t ≤ normalization C Q * budget n m p T) :
    (subdivisions (v.frequency r Q n) t : ℝ) ≤ countRate C r Q * (2:ℝ)^(4*L) := by
  apply (v.count_bound r hn ht hT ht').trans
  have hb := budget_binary p m hn' hT hT'
  have hs : (v.scans n:ℝ) ≤ 2^L := (Nat.cast_le.mpr (v.scans_bounds hn).2).trans hn'
  have hz : 0 ≤ budget n m p T := le_trans zero_le_one (budget_ge _ _ _ hT)
  rw [mul_assoc, show 4*L=L+3*L by omega,pow_add]
  gcongr

end Mode

end CoulombDynamics.FinalTime
