module

public import CoulombDynamics.Endpoints.Overhead
public import CoulombDynamics.Endpoints.Pairing

/-!
# The finite gate, width and depth estimates at the manuscript's scale
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Workspace

variable {n m g L C a Q : ℕ} {p : Parameters} {T ε : ℝ}
    {S : (Config n m g → ℂ) → Prop} {v : Mode} {f u : Overhead}

def Built (v : Mode) (C : ℕ) (r : Overhead) (S : (Config n m g → ℂ) → Prop)
    (p : Parameters) (T ε : ℝ) :=
  let L := budgetLog n m T ε
  AtDepth S (lab p T) (3*ε/4) (v.storage n * r L)
    (v.scans n * gateBound (r L) n m p T)
    ⌊v.total (r L) n m p T (v.levels C n L)⌋₊

theorem Built.serial {r : Overhead} (h : Built v C r S p T ε) :
    let L := budgetLog n m T ε
    ImplementsWithin S (lab p T) (3*ε/4) (v.storage n * r L)
      (v.scans n * gateBound (r L) n m p T) := AtDepth.serial h

theorem Mode.gate_rate (v : Mode) (f u : Overhead) (ht : Tuned C a L Q)
    (hn : 1 ≤ n) (hT : 0 ≤ T) (ha : Free.axisCost m ≤ axisRate L) :
    3*v.total (stageRate C f u Q) n m p T n+freeGates n m ≤
      v.scans n * gateBound (finalRate C a f u L) n m p T := by
  convert v.total_rate (p:=p) f u ht hn hT ha n using 1
  · unfold freeGates
    push_cast
    ring
  · unfold Mode.total gateBound budget
    ring

theorem Mode.depth_rate (v : Mode) (f u : Overhead) (ht : Tuned C a L Q)
    (hn : 1 ≤ n) (hT : 0 ≤ T) (hL : 1 ≤ L) (ha : Free.axisCost m ≤ axisRate L) :
    3*⌊v.total (stageRate C f u Q) n m p T (v.levels C n Q)⌋₊+Free.axisCost m ≤
    ⌊v.total (finalRate C a f u L) n m p T (v.levels C n L)⌋₊ := by
  apply Nat.le_floor
  push_cast
  refine le_trans ?_ ((v.total_rate f u ht hn hT ha (v.levels C n Q)).trans
    (v.total_mono hT _ (v.levels_le _ _ hL ht.index)))
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Nat.floor_le (v.total_nonneg _ _ _ _ hT _)) (by norm_num)
  · exact (show (Free.axisCost m:ℝ) ≤ 3*Free.axisCost m by linarith [Nat.cast_nonneg (α:=ℝ) (Free.axisCost m)]).trans (le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast (v.levels_pos (C:=C) (Q:=Q) hn)))

theorem build (r : ScalarSample p T (roundingBits C (budgetLog n m T ε)))
    (hi : Instance p n m C T ε) (hs : Sector S) (hc : Enough a C f u)
    (ht : Tuned C a (budgetLog n m T ε) Q)
    (hl : ∀ h : 0 < r.beta, ∀ z : Stage, z.Used r h n m →
      z.localStep r h (frameOrder C (budgetLog n m T ε)) C Q S v f u) :
    Built v C (finalRate C a f u) S p T ε := by
  have h := solve_sample r hi hs hc ht hl
  have ha : Free.axisCost m ≤ axisRate (budgetLog n m T ε) :=
    Free.axisCost_le hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one le_rfl
  refine h.mono le_rfl ?_ (v.gate_rate f u ht hi.electrons hi.time ha)
    (v.depth_rate f u ht hi.electrons hi.time ((by decide : 1 ≤ 4).trans
      (budgetLog_min n m T ε)) ha)
  have hu : u Q ≤ finalRate C a f u (budgetLog n m T ε) := by
    have := ht.final_rate_le f u
    omega
  exact Nat.mul_le_mul_left _ hu

end CoulombDynamics.FinalTime
