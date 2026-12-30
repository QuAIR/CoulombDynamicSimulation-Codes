module

public import CoulombDynamics.Uniform.Startup.Widths

/-!
# Choosing register widths after the accuracy scan
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Startup

open Execution Model Machine CoulombDynamics.Frame

open FinalTime Returns

variable {n m C b K : ℕ} {p : Parameters} {T ε : ℝ}

/-- This test sizes its bank from the current signed reply. No later
reply or precision bound enters the acceptance decision. -/
def checkCode (z : ℤ) := Scan.test (Nat.clog 2 z.natAbs) z

theorem checkCode_eq (z : ℤ) :
    checkCode z = if accepts z then 1 else 0 :=
  Scan.correct (Nat.le_pow_clog (by decide) _)

def LocalScan (f : ℕ → ℤ) (b : ℕ) :=
  checkCode (f b) = 1 ∧ ∀ i < b, checkCode (f i) = 0

theorem local_iff {f : ℕ → ℤ} : LocalScan f b ↔ Stop f b := by
  simp [LocalScan,checkCode_eq,Stop]

def Produces (n m K : ℕ) (a : Supply p T) (s : ∀ i, DyadicSample i ε) (b : ℕ) :=
  let w := bank n m b K (a.time 0).code (s b).code
  let R := readRatio n m w a s b
  LocalScan (fun i => (s i).code) b ∧ b ≤ w ∧ w ≤ ceiling (outputLog n m T ε K) ∧
    (∀ i ≤ b, Nat.clog 2 (s i).code.natAbs ≤ w) ∧
    ∃ d ≤ w, ∃ k ≤ w, Doubling.Ends R w d ∧ Doubling.Ends K w k ∧
      max 4 (Doubling.run R w d .index) = readIndex n m a s b ∧
      max 4 (Doubling.run R w d .index) + Doubling.run K w k .index + 3 =
        Clock.gateLog n m K a s b ∧
      work b d k ≤ rate * (3*(w+1)) ∧ bits w ≤ rate * (w+1)

/-- From an actual stop, both indices are produced by first-zero
loops. Neither the error nor the physical duration is a real-valued
register. A single final-time call may omit the second loop. -/
theorem configureCuts (hi : Instance p n m C T ε) (a : Supply p T)
    (s : ∀ i, DyadicSample i ε) (hs : Stop (fun k => (s k).code) b) (K : ℕ) :
    Produces n m K a s b := by
  unfold Produces
  intro w R
  obtain ⟨hl,hu⟩ := bank_size hi a s hs K
  obtain ⟨hb,_,d,hd,k,hk,hd',hk',he,hc⟩ := configuredAt hi a s hs K hl
  have hw : budgetLog n m T ε + 4 ≤ w := by
    change outputLog n m T ε K + 4 ≤ w at hl
    unfold outputLog at hl
    omega
  obtain ⟨_,_,j,_,hj,hj',_⟩ := configure hi a s hs hw
  refine ⟨local_iff.mpr hs,hb,hu,?_,d,hd,k,hk,hd',hk',?_,he,hc⟩
  · intro i hi'
    exact (Nat.clog_le_of_le_pow
      ((read_bound s hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one hs).2 i hi')).trans hw
  rw [Doubling.unique hd' hj]
  exact hj'

end CoulombDynamics.Uniform.Startup
