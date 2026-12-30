module

public import CoulombDynamics.Endpoints.Maker.Low

/-!
# A finite branch test for borrowing and its one-electron boundary
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Builder

open Workspace.Borrow Fermion

variable {n m g C c l a Q L : ℕ} {p : Parameters} {T ε : ℝ}
    {f u s r y : Overhead}

def Borrower (g C c : ℕ) (f u s y : Overhead) : Type :=
  ∀ {n m L Q a : ℕ} {p : Parameters} {T ε : ℝ},
    Instance p n m C T ε → budgetLog n m T ε = L → Tuned C a L Q →
    s Q ≤ n → ∀ l, n ≤ c*l → ∀ h : 2*l ≤ n, ∀ t : ScalarSample p T (roundingBits C L),
      Calls t (frameOrder C L) C Q (Paired (donors n l h) (α:=Record m g)) .borrowed f u y

def Pairs (g C c : ℕ) (r : Overhead) : Type :=
  ∀ {n m : ℕ} {p : Parameters} {T ε : ℝ}, Instance p n m C T ε →
    ∀ (s : Supply p T) (e : ∀ i, DyadicSample i ε) (k : ℕ), Stop (fun i => (e i).code) k →
    ∀ l, n ≤ c*l → ∀ pair : Pairing n l,
      Low (Paired pair : (Config n m g → ℂ) → Prop) p T ε (r (readIndex n m s e k))

def pairRate (C a : ℕ) (f u y s r : Overhead) :=
  price C a f u y + (s.subst (allowance C a)+1)*r

def Fermions (g C : ℕ) (r : Overhead) : Type :=
  ∀ {n m : ℕ} {p : Parameters} {T ε : ℝ}, Instance p n m C T ε →
    ∀ (s : Supply p T) (e : ∀ i, DyadicSample i ε) (k : ℕ), Stop (fun i => (e i).code) k →
      Low (Alternating : (Config n m g → ℂ) → Prop) p T ε (r (readIndex n m s e k))

/-- The canonical paired circuit already acts on the required wires.
There is no external pairing list to load, complete, or permute. -/
def original {S : (Config n m g → ℂ) → Prop}
    (z : Output .borrowed C r S p T ε L) : Low S p T ε (r L) :=
  serial (MarkedBuilt.mono z le_rfl (by simp [Mode.storage])
    (by simp [Mode.scans]) le_rfl (by simp [Mode.scans]) le_rfl)

def Template (g C c : ℕ) (r : Overhead) : Type :=
  ∀ {n m : ℕ} {p : Parameters} {T ε : ℝ}, Instance p n m C T ε →
    ∀ (s : Supply p T) (e : ∀ i, DyadicSample i ε) (k : ℕ), Stop (fun i => (e i).code) k →
    ∀ l, n ≤ c*l → ∀ hl : 2*l ≤ n,
      Low (Paired (donors n l hl) (α:=Record m g)) p T ε (r (readIndex n m s e k))

/-- Only the number of paired records is needed at this point. -/
def template (h : Borrower g C c f u s y) (ha : Enough a C f u) (hd : All g C .scan r) :
    Template g C c (pairRate C a f u y s r) := by
  intro n m p T ε hi t e k hk l hl hfit
  let J := readIndex n m t e k
  let Q := resolution C a J
  if h₀ : s Q ≤ n then
    let x := fromAnswers hi (Sector.pairs (donors n l hfit)
      (m:=m) (g:=g)) t e hk ha (v:=.borrowed) (y:=y)
      (fun δ hδ hJ => h hδ hJ (resolution_tuned C a _) h₀ l hl hfit
        (t.sample (roundingBits C J)))
    exact (original x).widen hi.time (Nat.le_add_right _ _)
  else
    have hs : n ≤ (s.subst (allowance C a)) J := by
      rw [Overhead.subst_apply]
      exact (Nat.le_of_not_ge h₀).trans (s.monotone (resolution_tuned C a J).high)
    exact (fallback (hd hi t e k hk) hi hs).widen hi.time (Nat.le_add_left _ _)

/-- A supplied pair table only changes the numbers on the data ports. -/
def pairs (x : Template g C c f) : Pairs g C c f := by
  intro n m p T ε hi t e k hk l hl z
  have hn : n ≤ 2^readIndex n m t e k := by
    have hw : n ≤ 2^budgetLog n m T ε := by exact_mod_cast hi.scale.1
    exact hw.trans (Nat.pow_le_pow_right (by decide)
      (readIndex_spec n m hi.time hi.accuracy t e hk).1)
  exact Listing.InPlace.marked_pairs z hn (x hi t e k hk l hl (pairing_bound z))

/-- The fully antisymmetric generator uses its own fixed donors.
All calls, including those at intermediate return times, operate
without a classical array of pair endpoints. -/
def fermions (hp : Template g C 3 f) (hd : All g C .scan s) :
    Fermions g C (f+(1+1)*s) := by
  intro n m p T ε hi t e k hk
  have hn := hi.electrons
  if h : n = 1 then
    have h₁ : n ≤ (1 : Overhead) (readIndex n m t e k) := h.le
    exact (fallback (hd hi t e k hk) hi h₁).widen hi.time (Nat.le_add_left _ _)
  else
    let u := donors n (n/2) (by omega)
    let x := hp hi t e k hk (n/2) (by omega) (by omega)
    exact (x.narrow (fun _ hψ => paired_of_alternating u hψ)).widen hi.time (Nat.le_add_right _ _)

end CoulombDynamics.FinalTime.Maker
