module

public import CoulombDynamics.Endpoints.Tuning

/-!
# Physical duration and the number of uniform subdivisions
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead

def normalization (C : ℕ) : Overhead :=
  let K := 2 + 3 * const C
  let X := 1 + input + input
  2 + 416*K + (16384*K*(2^20 * X^5))^2

theorem normalization_eq (C Q : ℕ) :
    (normalization C Q : ℝ) = polyOverhead C Q Q := by
  change ((2+416*(2+3*C)+(16384*(2+3*C)*(2^20*(1+Q+Q)^5))^2 : ℕ) : ℝ) = _
  unfold polyOverhead
  push_cast
  norm_num

theorem normalization_le {C L q Q : ℕ} (hL : L ≤ Q) (hq : q ≤ Q) :
    polyOverhead C L q ≤ (normalization C Q : ℝ) := by
  rw [normalization_eq]
  dsimp only [polyOverhead]
  gcongr

/-- Common size factor. One extra factor of the number of records
occurs in the number of direct-scan subdivisions. -/
def budget (n m : ℕ) (p : Parameters) (T : ℝ) := 1 + T * rate n m p

variable {n m b C L q Q : ℕ} {p : Parameters} {T ε : ℝ}

theorem budget_ge (n m : ℕ) (p : Parameters) (ht : 0 ≤ T) :
    1 ≤ budget n m p T :=
  le_add_of_nonneg_right (mul_nonneg ht (rate_nonneg _ _ _))

theorem budget_binary (p : Parameters) (m : ℕ) (h : (n:ℝ) ≤ 2^L)
    (ht : 0 ≤ T) (ht' : 1+T ≤ 2^L) :
    budget n m p T ≤ 2^(3*L) := by
  have hu : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 1 + T * ((2:ℝ)^L * 2^L) := by
      have h₀ := p.cutoff_nonneg m
      have hc : min (n:ℝ) (p.cutoff m) ≤ 2^L := (min_le_left _ _).trans h
      unfold budget rate
      gcongr
    _ ≤ (1+T)*((2:ℝ)^L * 2^L) := by
      rw [add_mul,one_mul]
      exact add_le_add_left (one_le_mul_of_one_le_of_one_le hu hu) _
    _ ≤ (2:ℝ)^L * ((2:ℝ)^L * 2^L) := by gcongr
    _ = _ := by rw [← pow_add,← pow_add,show L+(L+L)=3*L by omega]

theorem time_budget (r : ScalarSample p T b) (ha : p.Admissible n C) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (ht : 0 ≤ T) (he : 0 < ε) (he' : ε ≤ 1) (hL : budgetLog n m T ε ≤ Q)
    (hq : q ≤ Q) :
    r.duration n m q ≤ normalization C Q * budget n m p T := by
  refine (r.duration_le ha hn ht hm he he' q).trans ?_
  rw [budget,rate,← mul_assoc]
  apply mul_le_mul_of_nonneg_right (normalization_le hL hq)
  have := p.cutoff_nonneg m
  positivity

def subdivisions (k : ℕ) (t : ℝ) : ℕ := ⌈k*t⌉₊+1

theorem subdivisions_pos (k : ℕ) (t : ℝ) : 0 < subdivisions k t := Nat.succ_pos _

theorem subdivisions_below {k : ℕ} (h : 0 < k) (t : ℝ) :
    t / subdivisions k t ≤ 1 / (k:ℝ) := by
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (subdivisions_pos _ _)) (Nat.cast_pos.mpr h)).mpr
  rw [one_mul,mul_comm,subdivisions,Nat.cast_add]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by positivity))

theorem subdivisions_le {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (subdivisions k t : ℝ) ≤ k*t+2 := by
  unfold subdivisions
  push_cast
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (k:ℝ)*t by positivity)]

theorem subdivisions_budget {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (ht' : t ≤ normalization C Q * budget n m p T) :
    (subdivisions k t : ℝ) ≤ (k * (normalization C Q : ℝ) + 2) * budget n m p T := by
  refine (subdivisions_le ht).trans ?_
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ht' (by positivity))
    (le_mul_of_one_le_right (by norm_num) (budget_ge _ _ _ hT))

end CoulombDynamics.FinalTime
