module

public import CoulombDynamics.Endpoints.Bound

/-!
# Uniform resource envelopes and the small-size fallback
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Workspace.Borrow
variable {n m g k a C : ℕ} {p : Parameters} {T ε : ℝ} {v : Mode}
    {r s : Overhead}

def AllInputs (v : Mode) (g C : ℕ) (r : Overhead) : Prop :=
  ∀ n m : ℕ, ∀ p : Parameters, ∀ T ε : ℝ, Instance p n m C T ε →
    Built v C r (Labelled (g:=g) (n:=n) (m:=m)) p T ε

def ManyPairs (g C c : ℕ) (r : Overhead) : Prop :=
  ∀ n m : ℕ, ∀ p : Parameters, ∀ T ε : ℝ, Instance p n m C T ε →
    ∀ k, n ≤ c*k → ∀ e : Pairing n k,
      ImplementsWithin (Paired e) (lab p T : Op n m g) (3*ε/4) (r (budgetLog n m T ε))
        (gateBound (r (budgetLog n m T ε)) n m p T)

theorem AllInputs.scan (h : AllInputs .scan g C r) (hi : Instance p n m C T ε) :
    let j := budgetLog n m T ε
    ImplementsWithin (Labelled (g:=g) (n:=n) (m:=m)) (lab p T) (3*ε/4) (r j)
      (n * gateBound (r j) n m p T) := by
  simpa [Mode.scans, Mode.storage] using
    (h n m p T ε hi).serial

theorem AllInputs.table (h : AllInputs .full g C r) (hi : Instance p n m C T ε) :
    let j := budgetLog n m T ε
    AtDepth (Labelled (g:=g) (n:=n) (m:=m)) (lab p T) (3*ε/4) (n*r j)
      (gateBound (r j) n m p T)
      ⌊Mode.full.total (r j) n m p T (Mode.full.levels C n j)⌋₊ := by
  simpa [Built,Mode.scans,Mode.storage] using h n m p T ε hi

theorem scan_fallback (h : AllInputs .scan g C r) (hi : Instance p n m C T ε)
    (hs : n ≤ s (budgetLog n m T ε)) {S : (Config n m g → ℂ) → Prop} :
    let j := budgetLog n m T ε
    ImplementsWithin S (lab p T) (3*ε/4) (((s+1)*r) j) (gateBound (((s+1)*r) j) n m p T) := by
  have hb := h.scan hi
  refine ((hb.restrict (R:=S) (fun _ _ => trivial))).weaken ?_ ?_
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · rw [Overhead.times_eval,gateBound,gateBound,Nat.cast_mul,← mul_assoc,← mul_assoc]
    have h₁ : (n:ℝ) ≤ (↑((s+1) (budgetLog n m T ε)):ℝ) := by
      exact_mod_cast (hs.trans (Nat.le_succ _))
    have hh := rate_nonneg n m p
    have := hi.time
    gcongr

theorem Built.pairs {e : Pairing n k} (h : Built (m:=m) (g:=g) .borrowed C r (Paired (donors n k
    (pairing_bound e))) p T ε) :
    let j := budgetLog n m T ε
    ImplementsWithin (Paired e) (lab p T : Op n m g) (3*ε/4) (r j)
      (gateBound (r j) n m p T) := by
  have hh := arbitrary_pairs _ e h
  simpa [Mode.storage,Mode.scans] using hh.serial

end CoulombDynamics.FinalTime
