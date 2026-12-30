module

public import CoulombDynamics.Endpoints.Builder.Cost

/-!
# Termination on scalar answers and choice of the resolution
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Builder

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead

variable {n m g C a k : ℕ} {v : Mode} {r f u y : Overhead} {ε δ T : ℝ} {p : Parameters}
    {S : (Config n m g → ℂ) → Prop}

theorem Output.guard (h : Output v C r S p T δ) (ht : 0 ≤ T) (he : δ ≤ ε)
    (hl : budgetLog n m T ε ≤ budgetLog n m T δ)
    (hu : budgetLog n m T δ ≤ budgetLog n m T ε+3) :
    Output v C (guardedRate r) S p T ε := by
  have hf : r (budgetLog n m T δ) ≤ guardedRate r (budgetLog n m T ε) := by
    rw [guardedRate,subst_apply]
    exact r.monotone hu
  have hlevel := v.levels_le C n (show 1 ≤ budgetLog n m T ε by
    have := budgetLog_min n m T ε; omega) hl
  have hg := mul_le_mul_of_nonneg_left (gateBound_mono (P:=p) (n:=n) (m:=m) hf ht)
    (Nat.cast_nonneg (v.scans n))
  apply Scheduled.mono h (by linarith) (Nat.mul_le_mul_left _ hf) hg ?_ (volume_mono _ hg) hf
  exact Nat.floor_mono ((v.total_mono ht _ hlevel).trans (total_mono v ht hf _))

/-- A common index selects the precision, mesh resolution and all
branch tests. The auxiliary tolerance is used only to prove the bound. -/
theorem from_answers (hi : Instance p n m C T ε) (hs : Sector S)
    (s : Supply p T) (e : ∀ k, DyadicSample k ε) (stop : Stop (fun k => (e k).code) k)
    (hc : Enough a C f u)
    (hl : ∀ δ, Instance p n m C T δ → budgetLog n m T δ = readIndex n m s e k →
      GeneratedShort C (resolution C a (readIndex n m s e k)) p T δ S v f u y) :
    Output v C (guardedRate (price C a f u y)) S p T ε := by
  obtain ⟨h₁,h₂⟩ := readIndex_spec n m hi.time hi.accuracy s e stop
  obtain ⟨δ,he,he',hJ⟩ := stricter hi.electrons hi.time hi.accuracy h₁
  have hδ : Instance p n m C T δ :=
    ⟨hi.admissible,hi.electrons,hi.cutoff,hi.time,he,he'.trans_lt hi.tol⟩
  have hp := hl δ hδ hJ
  rw [← hJ] at hp h₁ h₂
  exact (build (s.sample _) hδ hs hc (resolution_tuned C a _) hp).guard hi.time he' h₁ h₂

def LabelledFamily (v : Mode) (g C : ℕ) (r : Overhead) : Prop :=
  ∀ n m : ℕ, ∀ p : Parameters, ∀ T ε : ℝ, Instance p n m C T ε →
    Output v C r (Labelled (g:=g) (n:=n) (m:=m)) p T ε

theorem LabelledFamily.basic (h : LabelledFamily v g C r) : AllInputs v g C r :=
  fun n m p T ε hi => (h n m p T ε hi).built

theorem from_labelled (h : GeneratedLabelled g C v f u y) (ha : Enough a C f u)
    (hi : Instance p n m C T ε) (t : Supply p T) (e : ∀ i, DyadicSample i ε)
    (hk : Stop (fun i => (e i).code) k) :
    Output v C (guardedRate (price C a f u y)) (Labelled (n:=n) (m:=m) (g:=g)) p T ε := by
  apply from_answers hi Sector.all t e hk ha
  intro δ hδ hJ
  rw [← hJ]
  exact h n m p T δ hδ _ _ (resolution_tuned C a _)

theorem labelled (h : GeneratedLabelled g C v f u y) :
    ∃ r : Overhead, LabelledFamily v g C r := by
  obtain ⟨a,ha⟩ := enough_exists C f u
  refine ⟨guardedRate (price C a f u y),?_⟩
  intro n m p T ε hi
  let e := fun i => DyadicSample.ofFloor i ε
  obtain ⟨k,hk,_⟩ := terminating e hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  exact from_labelled h ha hi (witness p T) e hk

end CoulombDynamics.FinalTime.Builder
