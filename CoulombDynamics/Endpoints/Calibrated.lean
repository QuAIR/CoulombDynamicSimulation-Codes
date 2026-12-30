module

public import CoulombDynamics.Uniform.Read
public import CoulombDynamics.Endpoints.Fermions

/-!
# Using only the calibrated input size to set all simulation parameters
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead

variable {n m g C a Q k : ℕ} {v : Mode} {r f u : Overhead} {ε δ T : ℝ} {p : Parameters}
  {S : (Config n m g → ℂ) → Prop}

def guardedRate (r : Overhead) : Overhead := r.subst (input+3)

theorem Built.guard (h : Built v C r S p T δ) (ht : 0 ≤ T) (he : δ ≤ ε)
    (hl : budgetLog n m T ε ≤ budgetLog n m T δ)
    (hu : budgetLog n m T δ ≤ budgetLog n m T ε+3) :
    Built v C (guardedRate r) S p T ε := by
  have hf : r (budgetLog n m T δ) ≤ guardedRate r (budgetLog n m T ε) := by
    rw [guardedRate,subst_apply]
    exact r.monotone hu
  have hlevel := v.levels_le C n (show 1 ≤ budgetLog n m T ε by
    have := budgetLog_min n m T ε; omega) hl
  apply AtDepth.mono h (by linarith) (Nat.mul_le_mul_left _ hf)
    (mul_le_mul_of_nonneg_left (gateBound_mono hf ht) (Nat.cast_nonneg _))
  apply Nat.floor_mono
  apply le_trans (v.total_mono ht _ hlevel)
  have hh := zero_le_one.trans (budget_ge n m p ht)
  unfold Mode.total
  gcongr

/-- The branch proof is valid for any legal finite answers to the scalar
queries. Neither the auxiliary tolerance nor an exact real comparison is
needed in the choice of precision or in the input to the short step. -/
theorem build_calibrated (hi : Instance p n m C T ε) (hs : Sector S)
    (s : Supply p T) (e : ∀ k, DyadicSample k ε) (stop : Stop (fun k => (e k).code) k)
    (hc : Enough a C f u)
    (hl : let J := readIndex n m s e k
          let Q := resolution C a J
          let y := s.sample (roundingBits C J)
          ∀ h : 0 < y.beta, ∀ z : Stage, z.Used y h n m →
            z.localStep y h (frameOrder C J) C Q S v f u) :
    Built v C (guardedRate (finalRate C a f u)) S p T ε := by
  obtain ⟨h₁,h₂⟩ := readIndex_spec n m hi.time hi.accuracy s e stop
  obtain ⟨δ,he,he',hJ⟩ := stricter hi.electrons hi.time hi.accuracy h₁
  have hδ : Instance p n m C T δ :=
    ⟨hi.admissible,hi.electrons,hi.cutoff,hi.time,he,he'.trans_lt hi.tol⟩
  dsimp only at hl
  rw [← hJ] at hl h₁ h₂
  exact (build (s.sample _) hδ hs hc (resolution_tuned C a _) hl).guard hi.time he' h₁ h₂

end CoulombDynamics.FinalTime
