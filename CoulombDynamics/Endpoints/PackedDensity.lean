module

public import CoulombDynamics.Endpoints.Stage
public import CoulombDynamics.Workspace.Borrow.Allowance

/-!
# Stricter entry estimates for paired labels
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Workspace.Borrow

variable {n m g b C L q : ℕ} {p : Parameters} {T : ℝ}
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)

theorem Stage.densePacked (g : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 15 ≤ q) :
    Dense (2 * r.records n) q ((1/256)/16) (z.span r h n m q) (z.table r h n m g q) := by
  have hN : 1 ≤ recordCount n r.Replica := le_trans (by decide) (r.coarse.size_lower hn)
  have hD := chosenScale_ge hN (bandsNeeded_pos n m) m q
  have hc := energy_coverage (n:=n) (m:=m) (g:=g) r.kappa_nonneg r.kappa_bound hD
  have hs := scale_for_packing (r.records n) m (bandsNeeded n m) q hq
  cases z with
  | bare => exact bareTerms_dense _ _ _ (by omega) hN hm (by norm_num) _
  | rotation =>
    exact rotationTerms_dense _ _ (r.box_window h) hD hc (bandsNeeded_pos _ _) hN
      (by norm_num) (by norm_num) hs
  | central =>
    exact centralTerms_dense _ _ (r.box_window h) hD hc (bandsNeeded_pos _ _) hN
      (by norm_num) (by norm_num) hs _

end CoulombDynamics.FinalTime
