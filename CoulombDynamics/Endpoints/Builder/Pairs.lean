module

public import CoulombDynamics.Endpoints.Builder.Serial
public import CoulombDynamics.Endpoints.Fermions

/-!
# Pair promises and the full antisymmetric sector
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Builder

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Fermion Workspace.Borrow

variable {n m g c C a k : ℕ} {p : Parameters} {T ε : ℝ} {f u s r y : Overhead}

def pairPrice (C a : ℕ) (f u y s r : Overhead) : Overhead :=
  guardedRate (price C a f u y) + (guardedRate (s.subst (allowance C a))+1)*r

theorem from_pairs (h : GeneratedBorrowed g C c f u s y) (ha : Enough a C f u)
    (hd : LabelledFamily .scan g C r) (hi : Instance p n m C T ε)
    (t : Supply p T) (e : ∀ i, DyadicSample i ε) (hk : Stop (fun i => (e i).code) k)
    (l : ℕ) (hl : n ≤ c*l) (pairs : Pairing n l) :
    LowSpace (Paired pairs : (Config n m g → ℂ) → Prop) p T ε
      (pairPrice C a f u y s r (budgetLog n m T ε)) := by
  let L := budgetLog n m T ε
  let J := readIndex n m t e k
  let Q := resolution C a J
  by_cases h₀ : s Q ≤ n
  · have hx : Output .borrowed C (guardedRate (price C a f u y))
        (Paired (donors n l (pairing_bound pairs)) (α:=Record m g)) p T ε := by
      apply from_answers hi (Sector.pairs _) t e hk ha
      intro δ hδ hJ
      change s (resolution C a (readIndex n m t e k)) ≤ n at h₀
      rw [← hJ] at h₀ ⊢
      exact h n m p T δ hδ _ _ (resolution_tuned C a _) h₀ l hl (pairing_bound pairs)
    exact (via_donors pairs hx).mono hi.time (Nat.le_add_right _ _)
  have hs : n ≤ guardedRate (s.subst (allowance C a)) L := by
    have h₂ := (readIndex_spec n m hi.time hi.accuracy t e hk).2
    rw [guardedRate,Overhead.subst_apply,Overhead.subst_apply]
    exact (Nat.le_of_not_ge h₀).trans (s.monotone
      ((resolution_tuned C a J).high.trans ((allowance C a).monotone h₂)))
  exact (hd.fallback hi hs).mono hi.time (Nat.le_add_left _ _)

def PairFamily (g C c : ℕ) (r : Overhead) : Prop :=
  ∀ n m, ∀ p : Parameters, ∀ T ε : ℝ, Instance p n m C T ε →
    ∀ k, n ≤ c*k → ∀ e : Pairing n k,
      LowSpace (Paired e : (Config n m g → ℂ) → Prop) p T ε (r (budgetLog n m T ε))

def FermionFamily (g C : ℕ) (r : Overhead) : Prop :=
  ∀ n m, ∀ p : Parameters, ∀ T ε : ℝ, Instance p n m C T ε →
    LowSpace (Alternating : (Config n m g → ℂ) → Prop) p T ε (r (budgetLog n m T ε))

theorem pairs (h : GeneratedBorrowed g C c f u s y) (hd : LabelledFamily .scan g C r) :
    ∃ t : Overhead, PairFamily g C c t := by
  obtain ⟨a,ha⟩ := enough_exists C f u
  refine ⟨pairPrice C a f u y s r,?_⟩
  intro n m p T ε hi
  let e := fun i => DyadicSample.ofFloor i ε
  obtain ⟨k,hk,_⟩ := terminating e hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  exact from_pairs h ha hd hi (witness p T) e hk

theorem PairFamily.basic (h : PairFamily g C c r) : ManyPairs g C c r :=
  fun n m p T ε hi k hk e => (h n m p T ε hi k hk e).basic

theorem FermionFamily.basic (h : FermionFamily g C r) : WithMargin g C r :=
  fun n m p T ε hi => (h n m p T ε hi).basic

theorem fermions (hp : PairFamily g C 3 r) (hd : LabelledFamily .scan g C s) :
    FermionFamily g C (r+(1+1)*s) := by
  intro n m p T ε hi
  have hn := hi.electrons
  by_cases h : n = 1
  · have h₁ : n ≤ (1 : Overhead) (budgetLog n m T ε) := h.le
    exact (hd.fallback hi h₁).mono hi.time (Nat.le_add_left _ _)
  let e := donors n (n/2) (by omega)
  exact ((hp n m p T ε hi (n/2) (by omega) e).restrict
    (fun _ hψ => paired_of_alternating e hψ)).mono hi.time (Nat.le_add_right _ _)

end CoulombDynamics.FinalTime.Builder
