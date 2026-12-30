module

public import CoulombDynamics.Returns.Consequences.ShortLower
public import CoulombDynamics.Returns.Consequences.Sparse
public import CoulombDynamics.Returns.Benchmark

/-!
# Endpoint, accuracy and sparse schedules with both finite cost bounds

The lower endpoints are proved separately without any upper routine.
Here a single final-time upper bound supplies the other half of each
comparison. The minimum is attained among all residual workspaces.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Model

variable {g C n m n₀ s K : ℕ} {P : Parameters} {b : Picture}
    {c ε₀ ε D T : ℝ} {r : Overhead}

/-- At the algorithmic spacing the count nK equals T n² min(n,Λ). -/
theorem algorithm_comparison (hs : FinalTime.FermionBound g C r)
    (hr : LowerRange g C c ε₀ n₀)
    (hn : n₀ ≤ n) (hm : 1 ≤ m) (hcap : 2*n ≤ g*modes m) (hp : P.Admissible n C)
    (b : Picture) (he : 0 < ε) (he' : ε ≤ ε₀) (hk : 1 ≤ K)
    (hT : T = K * algorithm n (P.cutoff m)) :
    let j := outputLog n m T ε K
    let a := T * (n:ℝ)^2 * min (n:ℝ) (P.cutoff m)
    Sandwich P n m g b ε (List.replicate K (algorithm n (P.cutoff m))) (r j)
      (a/4) (2*(overhead r j:ℝ)*a) := by
  have hn₂ := hr.2.2.2.1.trans hn
  have H := uniform_comparison hs hr hn hm hcap hp b he he' hk
    (detection_le_algorithm (by omega : 1 ≤ n) (P.cutoff_pos hm)) le_rfl
  dsimp only
  rw [algorithm_work (by omega : 1 ≤ n) (P.cutoff_pos hm) hT,hT,← mul_assoc]
  exact H

namespace Short

def workLog (n m : ℕ) := outputLog n m 1 (1/(n:ℝ)) (count n)

theorem comparison (hsolve : FinalTime.FermionBound g C r) (R : Response g C c ε₀ n₀ D)
    (hg : 0 < g) (hn : start n₀ D ε₀ ≤ n) (hp : P.Admissible n C)
    (hΛ : P.cutoff m = n) (b : Picture) :
    let j := workLog n m
    Sandwich P n m g b (1/(n:ℝ)) (gaps n) (r j)
      ((n:ℝ)^(7/2:ℝ)/4) (4*(overhead r j:ℝ)*(n:ℝ)^(7/2:ℝ)) := by
  intro j
  obtain ⟨hn₂,hm,_,he,_,hh,_,_,hd,hu,_⟩ := scale R hg hn hp hΛ
  have hn' : 1 ≤ n := by omega
  have h := upper_uniform hsolve hn' hm hp b (by positivity : 0 < 1/(n:ℝ))
    (he.trans_lt R.1.2.2.1) (count_pos hn') hh
  dsimp only at h
  have hcost := h.weaken (tight_bound P _ _ hn' hm (hd.le.trans hu))
  rw [duration hn'] at hcost
  have hupp : Achieves P n m g b (1/(n:ℝ)) (gaps n) (r j)
      (4*(overhead r j:ℝ)*(n:ℝ)^(7/2:ℝ)) := by
    refine hcost.weaken ?_
    change 2*(overhead r j:ℝ)*n*count n ≤ _
    rw [mul_assoc (2*(overhead r j:ℝ))]
    refine (mul_le_mul_of_nonneg_left (total_bounds hn').2 (by positivity)).trans_eq ?_
    ring
  refine ⟨hupp,hupp.minimum.1,?_,hupp.minimum.2⟩
  obtain ⟨w,l,hl,hr,hk⟩ := hupp.minimum.1
  rw [← hk]
  exact (floor R hg hn hp hΛ hl hr).2

theorem example_cost (hsolve : FinalTime.FermionBound g C r) (hg : 0 < g) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → ∀ P : Parameters, P.Admissible n C → P.cutoff m = n →
      (gaps n).sum = 1 ∧ 0 < gap n ∧ gap n < detection n (P.cutoff m) ∧
      ∀ b : Picture,
      let j := workLog n m
      Sandwich P n m g b (1/(n:ℝ)) (gaps n) (r j)
        ((n:ℝ)^(7/2:ℝ)/4) (4*(overhead r j:ℝ)*(n:ℝ)^(7/2:ℝ)) := by
  obtain ⟨c,ε₀,n₀,D,R⟩ := response_exists g C hg
  refine ⟨start n₀ D ε₀,?_⟩
  intro n m hn P hp hΛ
  obtain ⟨_,_,_,_,ht,hpos,_,_,hd,_⟩ := scale R hg hn hp hΛ
  exact ⟨ht,hpos,hd,comparison hsolve R hg hn hp hΛ⟩

end Short

namespace Example

def sparseLog (s : ℕ) (ε : ℝ) := outputLog (s^6) (s^11) 1 ε (s^9)

/-- The existing bounds differ by a factor of 4 (1+√n) in addition
to the upper overhead. No matching lower bound is asserted here. -/
theorem sparse_cost (hsolve : FinalTime.FermionBound g C r) (hr : LowerRange g C c ε₀ n₀)
    (hg : 1 ≤ g) (hs : sparseStart n₀ c ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε ≤ ε₀) (b : Picture) :
    let j := sparseLog s ε
    Sandwich P (s^6) (s^11) g b ε (sparse s) (r j)
      ((s:ℝ)^15/4) ((overhead r j:ℝ)*(s:ℝ)^15*(1+Real.sqrt (s^6:ℕ))) := by
  intro j
  have h₂ : 2 ≤ s := (le_max_left _ _).trans hs
  have h := upper_uniform hsolve (show 1 ≤ s^6 from Nat.succ_le_of_lt (by positivity))
    (show 1 ≤ s^11 from Nat.succ_le_of_lt (by positivity)) ha b he (he'.trans_lt hr.2.2.1)
    (show 1 ≤ s^9 from Nat.succ_le_of_lt (by positivity)) (show 0 < sparseGap s by
      unfold sparseGap; positivity)
  dsimp only at h
  rw [sparse_time h₂] at h
  have hupp : Achieves P (s^6) (s^11) g b ε (sparse s) (r j)
      ((overhead r j:ℝ)*(s:ℝ)^15*(1+Real.sqrt (s^6:ℕ))) := by
    have hpow : (s:ℝ)^6 ≤ (s:ℝ)^9 := pow_le_pow_right₀ (scale_pos h₂).le (by decide)
    apply h.weaken
    rw [returnBound,rate,cutoff h₂ hp,(sparse_scale h₂).2.2,Nat.cast_pow,Nat.cast_pow,
      min_eq_left hpow]
    exact le_of_eq (by unfold j sparseLog; ring)
  refine ⟨hupp,hupp.minimum.1,?_,hupp.minimum.2⟩
  obtain ⟨w,l,hl,hret,hcost⟩ := hupp.minimum.1
  have hlow := (sparse_floor hr hg hs hp ha he.le he' hl hret).2
  rw [hcost] at hlow
  rw [div_le_iff₀ (by norm_num),mul_comm _ (4:ℝ)]
  exact_mod_cast hlow

end Example
end CoulombDynamics.Returns
