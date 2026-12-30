module

public import CoulombDynamics.Endpoints.Returns
public import CoulombDynamics.Returns.Consequences.Examples

/-!
# Nonempty instances and three return schedules

One positive unit source realizes a matching family with arbitrary
spin multiplicity. Each schedule below uses the proved fermionic
compiler and physical detection constants.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Returns

open Matrix
open scoped Matrix.Norms.L2Operator

open Model Execution

variable {n : ℕ}

def unitSource : Parameters where
  side := 1
  sources := 1
  charge := fun _ => 1
  position := fun _ => 0
  side_ge := le_rfl
  charge_pos := fun _ => one_pos

theorem unitSource_allowed (hn : 1 ≤ n) : unitSource.Admissible n 1 := by
  constructor
  · simpa only [unitSource,one_mul] using hn
  · have : (1:ℝ) ≤ n := by exact_mod_cast hn
    change (∑ _i : Fin 1, (1:ℝ)) ≤ (↑(1:ℕ):ℝ)*n
    simpa using this

/-- For every sufficiently large particle count and every positive number of
outputs the optimum is attained, and the fermionic test set contains a unit vector. -/
theorem one_source_nonempty (g : ℕ) (hg : 0 < g) :
    ∃ (N : ℕ) (ε : ℝ), 0 < ε ∧ ε < 1/2 ∧
    ∀ n : ℕ, N ≤ n →
    let h := algorithm n (unitSource.cutoff n)
    (0 < detection n (unitSource.cutoff n) ∧ detection n (unitSource.cutoff n) ≤ h) ∧
    (∃ ψ : Config n n g → ℂ, Fermion.Alternating ψ ∧ Fermion.pair ψ ψ = 1) ∧
    ∀ K : ℕ, 0 < K → ∀ b : Picture,
       let T := List.replicate K h
       optimum unitSource n n g b ε T ∈ possible unitSource n n g b ε T ∧
       ((n:ℝ)*K/4) ≤ (optimum unitSource n n g b ε T : ℝ) := by
  obtain ⟨c,ε,n₀,r,hr,hm⟩ := matching (g:=g) hg 1
  obtain ⟨d,a,B,n₁,hd,_,_,hw⟩ := Fermion.physical_witness g 1 hg
  obtain ⟨hc,he,he',h₀,hf⟩ := hr
  refine ⟨max n₀ n₁,ε,he,he',?_⟩
  intro n hn
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  have hpos : 1 ≤ n := by omega
  have hpack : 2*n ≤ g*modes n := by
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ hg))
  have hs := unitSource_allowed hpos
  obtain ⟨h₁,h₂,_,_⟩ := hf n n hn₀ hpos hpack unitSource hs
  refine ⟨⟨h₁,h₂⟩,?_,?_⟩
  · have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hcut : 0 < d * unitSource.side / n :=
      div_pos (mul_pos hd unitSource.side_pos) hn'
    obtain ⟨ψ,o,hψ,hunit,_⟩ :=
      hw n n hn₁ hpos hpack unitSource hs _ hcut le_rfl .laboratory 0
    exact ⟨ψ,hψ,hunit⟩
  · intro K hK b
    have out := hm hn₀ hpos hpack hs b he le_rfl hK h₂ le_rfl
    exact ⟨out.2.1,out.2.2.1⟩

/-- A decreasing error detects gaps below the fixed-error clock. -/
theorem short_example (g C : ℕ) (hg : 0 < g) :
    ∃ (r : Overhead) (N : ℕ), ∀ n m : ℕ, N ≤ n → ∀ P : Parameters,
      P.Admissible n C → P.cutoff m = n →
      (Short.gaps n).sum = 1 ∧ 0 < Short.gap n ∧ Short.gap n < detection n (P.cutoff m) ∧
      ∀ b : Picture,
      let j := Short.workLog n m
      Sandwich P n m g b (1/(n:ℝ)) (Short.gaps n) (r j)
        ((n:ℝ)^(7/2:ℝ)/4) (4*(overhead r j:ℝ)*(n:ℝ)^(7/2:ℝ)) := by
  obtain ⟨r,h⟩ := (FinalTime.families g C hg).2.2.2
  exact ⟨r,Short.example_cost h.basic.exact_bound hg⟩

/-- Sparse returns with spacing of order n to the power minus three halves. -/
theorem sparse_example (g C : ℕ) (hg : 0 < g) :
    ∃ (r : Overhead) (ε₀ : ℝ) (N : ℕ), 0 < ε₀ ∧ ε₀ < 1/2 ∧
    ∀ s : ℕ, N ≤ s → ∀ P : Parameters, P.side = (s:ℝ)^2 → P.Admissible (s^6) C →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ b : Picture,
      let j := Example.sparseLog s ε
      Sandwich P (s^6) (s^11) g b ε (Example.sparse s) (r j)
        ((s:ℝ)^15/4) ((overhead r j:ℝ)*(s:ℝ)^15*(1+Real.sqrt (s^6:ℕ))) := by
  obtain ⟨r,h⟩ := (FinalTime.families g C hg).2.2.2
  obtain ⟨c,ε₀,n₀,hr⟩ := lowerRange_exists g C hg
  refine ⟨r, ε₀, Example.sparseStart n₀ c, hr.2.1, hr.2.2.1,?_⟩
  exact fun _ hs _ hp ha _ he he' b => Example.sparse_cost h.basic.exact_bound hr hg hs hp ha he he' b

/-- At the algorithmic clock the gate bounds take the final-time scale. -/
theorem algorithm_example (g C : ℕ) (hg : 0 < g) :
    ∃ (r : Overhead) (c ε₀ : ℝ) (n₀ : ℕ), LowerRange g C c ε₀ n₀ ∧
    ∀ {n m K : ℕ} {P : Parameters} {T ε : ℝ},
      n₀ ≤ n → 1 ≤ m → 2*n ≤ g*modes m → P.Admissible n C →
      ∀ b : Picture, 0 < ε → ε ≤ ε₀ → 1 ≤ K →
      T = K * algorithm n (P.cutoff m) →
      let j := outputLog n m T ε K
      let a := T * (n:ℝ)^2 * min (n:ℝ) (P.cutoff m)
      Sandwich P n m g b ε (List.replicate K (algorithm n (P.cutoff m))) (r j)
        (a/4) (2*(overhead r j:ℝ)*a) := by
  obtain ⟨r,h⟩ := (FinalTime.families g C hg).2.2.2
  obtain ⟨c,ε₀,n₀,hr⟩ := lowerRange_exists g C hg
  refine ⟨r,c,ε₀,n₀,hr,?_⟩
  intro n m K P T ε hn hm hcap ha b he he' hk ht
  exact algorithm_comparison h.basic.exact_bound hr hn hm hcap ha b he he' hk ht

end CoulombDynamics.Returns
