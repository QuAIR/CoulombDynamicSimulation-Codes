module

public import CoulombDynamics.Endpoints.Maker.Cost
public import CoulombDynamics.Endpoints.Builder.Input

/-!
# Finite scalar control for all three resource bounds
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Overhead Builder

variable {n m g C a k L : ℕ} {v : Mode} {r f u y : Overhead} {ε δ T : ℝ} {p : Parameters}
    {S : (Config n m g → ℂ) → Prop}

def Output.guard (h : Output v C r S p T δ L) (ht : 0 ≤ T) (he : δ ≤ ε)
    (hl : budgetLog n m T ε ≤ L)
    (hu : L ≤ budgetLog n m T ε+3) :
    Output v C (guardedRate r) S p T ε (budgetLog n m T ε) := by
  have hf : r L ≤ guardedRate r (budgetLog n m T ε) := by
    rw [guardedRate,subst_apply]
    exact r.monotone hu
  have hlevel := v.levels_le C n (show 1 ≤ budgetLog n m T ε by
    have := budgetLog_min n m T ε; omega) hl
  have hg := mul_le_mul_of_nonneg_left (gateBound_mono (P:=p) (n:=n) (m:=m) hf ht)
    (Nat.cast_nonneg (v.scans n))
  apply Execution.MarkedBuilt.mono h (by linarith) (Nat.mul_le_mul_left _ hf) hg ?_ (volume_mono _ hg) hf
  exact Nat.floor_mono ((v.total_mono ht _ hlevel).trans (total_mono v ht hf _))

/-- A finite control word fixes every call, including the subdivisions
and the choice of frame. The smaller tolerance is used only in proofs. -/
def fromAnswers (hi : Instance p n m C T ε) (hs : Sector S)
    (s : Supply p T) (e : ∀ k, DyadicSample k ε) (stop : Stop (fun k => (e k).code) k)
    (hc : Enough a C f u)
    (hl : let L := readIndex n m s e k
          ∀ δ, Instance p n m C T δ → budgetLog n m T δ = L →
            Calls (s.sample (roundingBits C L)) (frameOrder C L) C (resolution C a L) S v f u y) :
    Output v C (price C a f u y) S p T ε (readIndex n m s e k) := by
  let J := readIndex n m s e k
  obtain ⟨h₁,_⟩ := readIndex_spec n m hi.time hi.accuracy s e stop
  let d := stricterValue n m T J
  obtain ⟨he,he',hJ⟩ := stricterValue_spec hi.electrons hi.time hi.accuracy h₁
  have hδ : Instance p n m C T d :=
    ⟨hi.admissible,hi.electrons,hi.cutoff,hi.time,he,he'.trans_lt hi.tol⟩
  let hp := hl d hδ hJ
  exact MarkedBuilt.mono (build (s.sample _) hδ hs hc hJ (resolution_tuned C a _) hp)
    (by linarith) le_rfl le_rfl le_rfl le_rfl le_rfl

def Generator (g C : ℕ) (v : Mode) (r : Overhead)
    (target : ∀ n m, (Config n m g → ℂ) → Prop) : Type :=
  ∀ {n m : ℕ} {p : Parameters} {T ε : ℝ}, Instance p n m C T ε →
    ∀ (s : Supply p T) (e : ∀ i, DyadicSample i ε) (k : ℕ), Stop (fun i => (e i).code) k →
      Output v C r (target n m) p T ε (readIndex n m s e k)

theorem rate_guard (r : Overhead) (hi : Instance p n m C T ε)
    (s : Supply p T) (e : ∀ i, DyadicSample i ε) (hk : Stop (fun i => (e i).code) k) :
    r (readIndex n m s e k) ≤ guardedRate r (budgetLog n m T ε) := by
  rw [guardedRate,subst_apply]
  exact r.monotone (readIndex_spec n m hi.time hi.accuracy s e hk).2

def Output.display (hi : Instance p n m C T ε)
    (s : Supply p T) (e : ∀ i, DyadicSample i ε) (hk : Stop (fun i => (e i).code) k)
    (h : Output v C r S p T ε (readIndex n m s e k)) :
    Output v C (guardedRate r) S p T ε (budgetLog n m T ε) :=
  let hJ := readIndex_spec n m hi.time hi.accuracy s e hk
  h.guard hi.time le_rfl hJ.1 hJ.2

def All (g C : ℕ) (v : Mode) (r : Overhead) :=
  Generator g C v r (fun _ _ => Labelled)

theorem All.steps (gen : All g C v r) : Builder.LabelledFamily v g C (guardedRate r) := by
  intro n m p T ε hi
  let e := fun i => DyadicSample.ofFloor i ε
  obtain ⟨k,hk,_⟩ := terminating e hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  exact (Output.display hi (witness p T) e hk (gen hi (witness p T) e k hk)).scheduled

end CoulombDynamics.FinalTime.Maker
