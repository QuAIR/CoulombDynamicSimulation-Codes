module

public import CoulombDynamics.Endpoints.FinalTime
public import CoulombDynamics.Endpoints.Maker.Cluster
public import CoulombDynamics.Returns.Streaming.Benchmark
public import CoulombDynamics.Returns.Comparison

/-!
# Theorem 2 and Corollary 10. Fixed-output circuits and optimal gate counts
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

open Streaming CoulombDynamics.Uniform
open CoulombDynamics.Frame (DyadicSample)

variable {g : ℕ}

/-- A single marked output word for any positive list of gaps.
The circuit, including its auxiliary space, is fixed before selecting
the state, the cut or any permitted synthesis errors. -/
theorem irregularUpper (hg : 1 ≤ g) (C : ℕ) :
    ∃ r : Overhead, ∀ {n m : ℕ} {P : Parameters} {ε : ℝ},
      1 ≤ n → 1 ≤ m → P.Admissible n C → ∀ b : Picture, 0 < ε → ε < 1/2 →
      ∀ gaps : List ℝ, 1 ≤ gaps.length → (∀ t ∈ gaps, 0 < t) →
        let L := outputLog n m gaps.sum (ε/2) gaps.length
        FiniteProgram P n m g b ε gaps (r L) (overhead r) (charge r) L := by
  obtain ⟨r,⟨gen⟩⟩ := (FinalTime.Maker.generators hg C).2.2.2
  refine ⟨Clock.allKeys r,?_⟩
  intro n m P ε hn hm ha b he he' gaps hk pos
  have hi : FinalTime.Instance P n m C gaps.sum ε :=
    ⟨ha,hn,hm,List.sum_nonneg fun t ht => (pos t ht).le,he,he'⟩
  exact Clock.finite gen hi hk (witness P _) (fun i => DyadicSample.ofFloor i ε)
    gaps rfl rfl pos b

/-- Theorem 2, uniform upper bound in either picture. -/
theorem upper (hg : 1 ≤ g) (C : ℕ) :
    ∃ r : Overhead, ∀ {n m K : ℕ} {P : Parameters} {ε h : ℝ},
      1 ≤ n → 1 ≤ m → P.Admissible n C → ∀ b : Picture, 0 < ε → ε < 1/2 →
      1 ≤ K → 0 < h →
        let L := outputLog n m (K*h) (ε/2) K
        FiniteProgram P n m g b ε (List.replicate K h) (r L) (overhead r) (charge r) L := by
  obtain ⟨r,⟨gen⟩⟩ := (FinalTime.Maker.generators hg C).2.2.2
  refine ⟨Clock.allKeys r,?_⟩
  intro n m K P ε h hn hm ha b he he' hk hh
  have hi : FinalTime.Instance P n m C (K*h) ε := ⟨ha,hn,hm,by positivity,he,he'⟩
  refine Clock.finite gen hi hk (witness P _) (fun i => DyadicSample.ofFloor i ε)
    (List.replicate K h) ?_ (List.length_replicate ..) ?_ b
  · simp [List.sum_replicate,nsmul_eq_mul]
  · intro t ht
    rw [(List.mem_replicate.mp ht).2]
    exact hh

/-- The constants also certify that the detection-to-algorithm
interval is nonempty and lies inside the short-time range. -/
theorem matching (hg : 1 ≤ g) (C : ℕ) :
    ∃ (c ε₀ : ℝ) (n₀ : ℕ) (r : Overhead), LowerRange g C c ε₀ n₀ ∧
    ∀ {n m K : ℕ} {P : Parameters} {ε h : ℝ}, n₀ ≤ n → 1 ≤ m → 2*n ≤ g*modes m →
      P.Admissible n C → ∀ b : Picture, 0 < ε → ε ≤ ε₀ → 1 ≤ K →
      detection n (P.cutoff m) ≤ h → h ≤ algorithm n (P.cutoff m) →
        let j := outputLog n m (K*h) ε K
        Sandwich P n m g b ε (List.replicate K h) (r j)
          ((n:ℝ)*K/4) (2*(overhead r j:ℝ)*n*K) := by
  obtain ⟨c,ε₀,n₀,hr⟩ := lowerRange_exists g C hg
  obtain ⟨r,hs⟩ := (FinalTime.families g C hg).2.2.2
  refine ⟨c,ε₀,n₀,r,hr,?_⟩
  intro n m K P ε h hn hm hpack ha b he he' hk hd hu
  exact uniform_comparison hs.basic.exact_bound hr hn hm hpack ha b he he' hk hd hu

/-- Corollary 10, charging the lower bound to completed groups of gaps
and the upper bound to the actual requested times. -/
theorem irregular (hg : 1 ≤ g) (C : ℕ) :
    ∃ (c ε₀ : ℝ) (n₀ : ℕ) (r : Overhead), LowerRange g C c ε₀ n₀ ∧
    ∀ {n m : ℕ} {P : Parameters} {ε : ℝ}, n₀ ≤ n → 1 ≤ m → 2*n ≤ g*modes m →
      P.Admissible n C → ∀ b : Picture, 0 < ε → ε ≤ ε₀ →
      ∀ gaps : List ℝ, 1 ≤ gaps.length → (∀ h ∈ gaps, 0 < h ∧ h ≤ c*P.side/(2*n)) →
        let j := outputLog n m gaps.sum ε gaps.length
        Sandwich P n m g b ε gaps (r j) ((n:ℝ)*(effective (detection n (P.cutoff m)) gaps-1)/8)
          (returnBound (overhead r j) n m gaps.length P gaps.sum) := by
  obtain ⟨c,ε₀,n₀,hr⟩ := lowerRange_exists g C hg
  obtain ⟨r,hs⟩ := (FinalTime.families g C hg).2.2.2
  refine ⟨c,ε₀,n₀,r,hr,?_⟩
  intro n m P ε hn hm hpack ha b he he' gaps hk hgap
  exact irregular_comparison hs.basic.exact_bound hr hn hm hpack ha b he he' gaps hk hgap

/-- The two lists have identical length and total time. In the faster
clustered construction every output, including the ticks within a
cluster, is separated from its predecessor by at least one gate. -/
theorem clusteredComparison (hg : 1 ≤ g) (C : ℕ) :
    ∃ (ε₀ : ℝ) (r : Overhead), 0 < ε₀ ∧ ε₀ < 1/2 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ s₀ : ℕ, 2 ≤ s₀ ∧
      ∀ s : ℕ, s₀ ≤ s →
        ∀ P : Parameters, P.side = (s:ℝ)^2 → P.Admissible (s^6) C → ∀ b : Picture,
          Example.Benchmark r P s g ε b ∧ Example.Separated P s g b ε r := by
  obtain ⟨c,ε₀,n₀,hr⟩ := lowerRange_exists g C hg
  obtain ⟨r,⟨gen⟩⟩ := (FinalTime.Maker.generators hg C).2.2.2
  have hs := Clock.overheadFamily gen
  refine ⟨ε₀,Clock.allKeys r,hr.2.1,hr.2.2.1,?_⟩
  intro ε he he'
  refine ⟨max (Example.threshold n₀ C ε) (Example.threshold n₀ C (ε/2)),
    (le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro s h P hp ha b
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  obtain ⟨ht,_,hc⟩ := Example.large_enough (by positivity : 0 < ε/2) h₂
  exact ⟨Example.benchmark hs.basic.exact_bound hr hg he he' h₁ hp ha b,
    Clock.clustered gen ht hp ha he (he'.trans_lt hr.2.2.1) (by linarith) b⟩

end CoulombDynamics.Returns
