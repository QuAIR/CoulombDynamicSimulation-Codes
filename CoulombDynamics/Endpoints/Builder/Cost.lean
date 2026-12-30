module

public import CoulombDynamics.Endpoints.Builder.Step

/-!
# One polynomial for live storage, traversal and workspace
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Builder

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead Workspace

variable {n m g C a Q L : ℕ} {p : Parameters} {T ε : ℝ} {v : Mode}
    {f u y r : Overhead} {S : (Config n m g → ℂ) → Prop}

def price (C a : ℕ) (f u y : Overhead) : Overhead :=
  finalRate C a f u + finalRate C a f 1 + 6*y.subst (allowance C a) + 4*axisRate + 14 + (4*allowance C a + 5)

theorem price_eq (C a : ℕ) (f u y : Overhead) (L : ℕ) :
    price C a f u y L = finalRate C a f u L + finalRate C a f 1 L +
      6*y (allowance C a L) + 4*axisRate L + 14 + (4*allowance C a L + 5) := by
  simp only [price,plus_eval,times_eval,subst_apply]
  rfl

theorem price_ge (ht : Tuned C a L Q) (h : Free.axisCost m ≤ axisRate L) (f u y : Overhead) :
    finalRate C a f u L ≤ price C a f u y L ∧
    finalRate C a f 1 L ≤ price C a f u y L ∧
    work (2*y Q+1) m (roundingBits C L) ≤ price C a f u y L := by
  rw [price_eq]
  unfold work freeWork
  have := y.monotone ht.high
  have := ht.bits.trans ht.high
  omega

/-- The volume bound also counts empty loop iterations. -/
def volume (n : ℕ) (G : ℝ) := n + ⌊G⌋₊

theorem volume_mono {G G' : ℝ} (n : ℕ) (hg : G ≤ G') :
    volume n G ≤ volume n G' := Nat.add_le_add_left (Nat.floor_mono hg) _

def Output (v : Mode) (C : ℕ) (r : Overhead) (S : (Config n m g → ℂ) → Prop)
    (p : Parameters) (T ε : ℝ) : Prop :=
  let L := budgetLog n m T ε
  let G := v.scans n * gateBound (r L) n m p T
  Scheduled S (lab p T) (3*ε/4) (v.storage n * r L) G
    ⌊v.total (r L) n m p T (v.levels C n L)⌋₊ (volume n G) (r L)

theorem Output.built (h : Output v C r S p T ε) : Built v C r S p T ε := Scheduled.depth h

theorem total_mono (v : Mode) {a b : ℕ} (ht : 0 ≤ T) (ha : a ≤ b) (d : ℕ) :
    v.total a n m p T d ≤ v.total b n m p T d := by
  have hh := zero_le_one.trans (budget_ge n m p ht)
  unfold Mode.total
  gcongr

theorem build (sample : ScalarSample p T (roundingBits C (budgetLog n m T ε)))
    (hi : Instance p n m C T ε) (hs : Sector S) (hc : Enough a C f u)
    (ht : Tuned C a (budgetLog n m T ε) Q) (hl : GeneratedShort C Q p T ε S v f u y) :
    Output v C (price C a f u y) S p T ε := by
  have h := solve_sample sample hi hs hc ht hl
  have ha := Free.axisCost_le hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
    (le_refl (budgetLog n m T ε))
  obtain ⟨h₁,h₂,h₃⟩ := price_ge ht ha f u y
  have hu : u Q ≤ price C a f u y (budgetLog n m T ε) := by
    have := ht.final_rate_le f u
    omega
  refine h.mono le_rfl (Nat.mul_le_mul_left _ hu) ?_ ?_ ?_ h₃
  · exact (v.gate_rate f u ht hi.electrons hi.time ha).trans
      (mul_le_mul_of_nonneg_left (gateBound_mono h₁ hi.time) (Nat.cast_nonneg _))
  · exact (v.depth_rate f u ht hi.electrons hi.time ((by decide : 1 ≤ 4).trans
      (budgetLog_min n m T ε)) ha).trans (Nat.floor_mono (total_mono v hi.time h₁ _))
  apply volume_mono
  refine le_trans ?_ ((v.gate_rate f 1 ht hi.electrons hi.time ha).trans
    (mul_le_mul_of_nonneg_left (gateBound_mono h₂ hi.time) (Nat.cast_nonneg _)))
  have hh := v.total_nonneg (stageRate C f 1 Q) n m p hi.time n
  linarith [Nat.cast_nonneg (α:=ℝ) (freeGates n m)]

end CoulombDynamics.FinalTime.Builder
