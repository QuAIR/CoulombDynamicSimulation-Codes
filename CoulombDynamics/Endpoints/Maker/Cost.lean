module

public import CoulombDynamics.Endpoints.Maker.Step
public import CoulombDynamics.Endpoints.Builder.Cost

/-!
# A polynomial bound for the explicitly generated tape
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Overhead Workspace Builder

variable {n m g C a Q L : ℕ} {p : Parameters} {T ε : ℝ} {v : Mode}
    {f u y r : Overhead} {S : (Config n m g → ℂ) → Prop}

def Output (v : Mode) (C : ℕ) (r : Overhead) (S : (Config n m g → ℂ) → Prop)
    (p : Parameters) (T ε : ℝ) (L : ℕ) : Type :=
  let G := v.scans n * gateBound (r L) n m p T
  Execution.MarkedBuilt S (lab p T) (3*ε/4) (v.storage n * r L) G
    ⌊v.total (r L) n m p T (v.levels C n L)⌋₊ (volume n G) (r L)

theorem Output.scheduled (h : Output v C r S p T ε (budgetLog n m T ε)) :
    Builder.Output v C r S p T ε := h.base.scheduled

def build (sample : ScalarSample p T (roundingBits C L))
    (hi : Instance p n m C T ε) (hs : Sector S) (hc : Enough a C f u)
    (hL : budgetLog n m T ε = L) (ht : Tuned C a L Q)
    (hl : Calls sample (frameOrder C L) C Q S v f u y) :
    Output v C (price C a f u y) S p T ε L := by
  let h := solve_sample sample hi hs hc hL ht hl
  have ha := Free.axisCost_le hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
    hL.le
  obtain ⟨h₁,h₂,h₃⟩ := price_ge ht ha f u y
  have hu : u Q ≤ price C a f u y L := by
    have := ht.final_rate_le f u
    omega
  refine h.mono le_rfl (Nat.mul_le_mul_left _ hu) ?_ ?_ ?_ h₃
  · exact (v.gate_rate f u ht hi.electrons hi.time ha).trans
      (mul_le_mul_of_nonneg_left (gateBound_mono h₁ hi.time) (Nat.cast_nonneg _))
  · exact (v.depth_rate f u ht hi.electrons hi.time ((by decide : 1 ≤ 4).trans
      ((budgetLog_min n m T ε).trans hL.le)) ha).trans (Nat.floor_mono (total_mono v hi.time h₁ _))
  apply volume_mono
  refine le_trans ?_ ((v.gate_rate f 1 ht hi.electrons hi.time ha).trans
    (mul_le_mul_of_nonneg_left (gateBound_mono h₂ hi.time) (Nat.cast_nonneg _)))
  have hh := v.total_nonneg (stageRate C f 1 Q) n m p hi.time n
  linarith [Nat.cast_nonneg (α:=ℝ) (freeGates n m)]

end CoulombDynamics.FinalTime.Maker
