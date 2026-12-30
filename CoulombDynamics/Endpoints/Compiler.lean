module

public import CoulombDynamics.Endpoints.Calibrated

/-!
# Instantiation rules for the physical short-step implementations

The polynomial choices are shared across all scalar samples. The only
finite-size exception is a scan when the number of donor pairs is
insufficient, whose cost is proved here.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Workspace.Borrow

variable {g C c n m k Q : ℕ} {v : Mode} {f u s r : Overhead}
    {p : Parameters} {T ε : ℝ}

def Short (C Q : ℕ) (p : Parameters) (T ε : ℝ) (S : (Config n m g → ℂ) → Prop)
    (v : Mode) (f u : Overhead) : Prop :=
  ∀ r : ScalarSample p T (roundingBits C (budgetLog n m T ε)), ∀ h : 0 < r.beta,
    ∀ z : Stage, z.Used r h n m →
      z.localStep r h (frameOrder C (budgetLog n m T ε)) C Q S v f u

def LabelledSteps (g C : ℕ) (v : Mode) (f u : Overhead) : Prop :=
  ∀ n m : ℕ, ∀ p : Parameters, ∀ T ε : ℝ, Instance p n m C T ε →
    ∀ Q a, Tuned C a (budgetLog n m T ε) Q →
      Short C Q p T ε (Labelled (n:=n) (m:=m) (g:=g)) v f u

def BorrowedSteps (g C c : ℕ) (f u s : Overhead) : Prop :=
  ∀ n m : ℕ, ∀ p : Parameters, ∀ T ε : ℝ, Instance p n m C T ε →
    ∀ Q a, Tuned C a (budgetLog n m T ε) Q → s Q ≤ n →
    ∀ k, n ≤ c*k → ∀ hk : 2*k ≤ n,
      Short (m:=m) (g:=g) C Q p T ε (Paired (donors n k hk)) .borrowed f u

variable {k a : ℕ}

theorem LabelledSteps.read (h : LabelledSteps g C v f u) (ha : Enough a C f u)
    (hi : Instance p n m C T ε) (t : Supply p T) (e : ∀ i, DyadicSample i ε)
    (hk : Stop (fun i => (e i).code) k) :
    Built v C (guardedRate (finalRate C a f u)) (Labelled (n:=n) (m:=m) (g:=g)) p T ε := by
  apply build_calibrated hi Sector.all t e hk ha
  obtain ⟨δ,he,he',hJ⟩ := stricter hi.electrons hi.time hi.accuracy
    (readIndex_spec n m hi.time hi.accuracy t e hk).1
  have hδ : Instance p n m C T δ :=
    ⟨hi.admissible,hi.electrons,hi.cutoff,hi.time,he,he'.trans_lt hi.tol⟩
  dsimp only
  rw [← hJ]
  exact h n m p T δ hδ _ _ (resolution_tuned C a _) (t.sample _)

theorem LabelledSteps.compile (h : LabelledSteps g C v f u) :
    ∃ t : Overhead, AllInputs v g C t := by
  obtain ⟨a,ha⟩ := enough_exists C f u
  refine ⟨guardedRate (finalRate C a f u),?_⟩
  intro n m p T ε hi
  let e := fun i => DyadicSample.ofFloor i ε
  obtain ⟨k,hk,_⟩ := terminating e hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  exact h.read ha hi (witness p T) e hk

def fallbackRate (C a : ℕ) (f u s r : Overhead) : Overhead :=
  guardedRate (finalRate C a f u) + (guardedRate (s.subst (allowance C a))+1)*r

theorem BorrowedSteps.read (h : BorrowedSteps g C c f u s) (ha : Enough a C f u)
    (hd : AllInputs .scan g C r) (hi : Instance p n m C T ε)
    (t : Supply p T) (e : ∀ i, DyadicSample i ε) (hk : Stop (fun i => (e i).code) k)
    (l : ℕ) (hl : n ≤ c*l) (pairs : Pairing n l) :
    let j := budgetLog n m T ε
    let bound := fallbackRate C a f u s r j
    ImplementsWithin (Paired pairs) (lab p T : Op n m g) (3*ε/4) bound (gateBound bound n m p T) := by
  let L := budgetLog n m T ε
  let J := readIndex n m t e k
  let Q := resolution C a J
  obtain ⟨h₁,h₂⟩ := readIndex_spec n m hi.time hi.accuracy t e hk
  by_cases h₀ : s Q ≤ n
  · have hx : Built .borrowed C (guardedRate (finalRate C a f u))
        (Paired (donors n l (pairing_bound pairs)) (α:=Record m g)) p T ε := by
      apply build_calibrated hi (Sector.pairs _) t e hk ha
      obtain ⟨δ,he,he',hJ⟩ := stricter hi.electrons hi.time hi.accuracy h₁
      have hδ : Instance p n m C T δ :=
        ⟨hi.admissible,hi.electrons,hi.cutoff,hi.time,he,he'.trans_lt hi.tol⟩
      change s (resolution C a (readIndex n m t e k)) ≤ n at h₀
      dsimp only
      rw [← hJ] at h₀ ⊢
      exact h n m p T δ hδ _ _ (resolution_tuned C a _) h₀ l hl (pairing_bound pairs) (t.sample _)
    have he : guardedRate (finalRate C a f u) L ≤ fallbackRate C a f u s r L :=
      Nat.le_add_right _ _
    exact (Built.pairs (e:=pairs) hx).weaken he (gateBound_mono he hi.time)
  · have hs : n ≤ guardedRate (s.subst (allowance C a)) L := by
      rw [guardedRate,Overhead.subst_apply,Overhead.subst_apply]
      exact (Nat.le_of_not_ge h₀).trans (s.monotone
        ((resolution_tuned C a J).high.trans ((allowance C a).monotone h₂)))
    have he : ((guardedRate (s.subst (allowance C a))+1)*r) L ≤
        fallbackRate C a f u s r L := Nat.le_add_left _ _
    exact (scan_fallback hd hi hs).weaken he (gateBound_mono he hi.time)

theorem BorrowedSteps.compile (h : BorrowedSteps g C c f u s) (hd : AllInputs .scan g C r) :
    ∃ t : Overhead, ManyPairs g C c t := by
  obtain ⟨a,ha⟩ := enough_exists C f u
  refine ⟨fallbackRate C a f u s r,?_⟩
  intro n m p T ε hi
  let e := fun i => DyadicSample.ofFloor i ε
  obtain ⟨k,hk,_⟩ := terminating e hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  exact h.read ha hd hi (witness p T) e hk

end CoulombDynamics.FinalTime
