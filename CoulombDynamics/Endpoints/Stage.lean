module

public import CoulombDynamics.Endpoints.Flow
public import CoulombDynamics.Uniform.Duration

/-!
# The three generators used by the physical schedules
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Workspace.Borrow

inductive Stage
  | bare
  | rotation
  | central
  deriving DecidableEq

namespace Stage

variable {n m g b C L q : ℕ} {p : Parameters} {T : ℝ}
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)

def table (n m g q : ℕ) : GeneratorTable n m g r.Replica :=
  match z with
  | .bare => bareTerms (r.box h) r.table r.kappa
  | .rotation => rotationTerms (r.box h) r.table r.kappa (r.scale n m q) q
  | .central => centralTerms (r.box h) r.table r.kappa (r.scale n m q) q

def span (n m q : ℕ) : ℝ :=
  match z with
  | .bare => bareDivisor (r.records n) ((r.box h).cutoff m) * r.time.down
  | .rotation => 1
  | .central => (r.scale n m q)^2 * r.time.down

def Used (n m : ℕ) : Prop :=
  match z with
  | .bare => (r.box h).cutoff m ≤ n
  | .rotation | .central => ¬ (r.box h).cutoff m ≤ n

theorem nonneg (n m q : ℕ) : 0 ≤ z.span r h n m q := by
  have ht := r.time.nonneg
  have hc := cutoff_nonnegative (r.box h) m
  cases z <;> simp only [span,bareDivisor] <;> positivity

theorem le_duration (hz : z.Used r h n m) (q : ℕ) :
    z.span r h n m q ≤ r.duration n m q := by
  have ht := r.time.nonneg
  rw [ScalarSample.duration,dite_eq_left h,duration]
  cases z <;> simp only [Used] at hz <;> simp only [span,hz,ite_true,ite_false,ScalarSample.scale]
  · exact le_rfl
  · exact (by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_right (by positivity))
  · exact le_add_of_nonneg_left (by positivity)

theorem bounded (ha : p.Admissible n C) (hn : 1 ≤ n) (h₁ : (n:ℝ) ≤ 2^L)
    (hm : (m:ℝ) ≤ 2^L) (ht : 0 ≤ T) (hu : T ≤ 2^L) (q : ℕ) :
    Height (scheduleBits C L b q) (z.span r h n m q) := by
  cases z with
  | bare => exact (height_bare r ha hn h₁ hm ht hu h).mono (by unfold scheduleBits scaleBits; omega)
  | rotation => exact Height.one _
  | central => exact (height_central r ha hn h₁ hm ht hu q).mono (by unfold scheduleBits; omega)

theorem equivariant (n m g q : ℕ) : Equivariant (z.table r h n m g q) := by
  cases z with
  | bare => exact bare_equivariant _ _ _
  | rotation => exact rotation_equivariant _ _ _ _ _
  | central => exact central_equivariant _ _ _ _ _

theorem dense (g : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q) :
    Dense (2 * r.records n) q (1/256) (z.span r h n m q) (z.table r h n m g q) := by
  have hN : 1 ≤ recordCount n r.Replica := le_trans (by decide) (r.coarse.size_lower hn)
  have hD := chosenScale_ge hN (bandsNeeded_pos n m) m q
  have hc := energy_coverage (n:=n) (m:=m) (g:=g) r.kappa_nonneg r.kappa_bound hD
  have hs := chosenScale_condition (r.records n) m (bandsNeeded n m) q
  cases z with
  | bare => exact bareTerms_dense _ _ _ hq hN hm (by norm_num) _
  | rotation =>
    exact rotationTerms_dense _ _ (r.box_window h) hD hc (bandsNeeded_pos _ _) hN
      (by norm_num) (by norm_num) hs
  | central =>
    exact centralTerms_dense _ _ (r.box_window h) hD hc (bandsNeeded_pos _ _) hN
      (by norm_num) (by norm_num) hs _

theorem flow (g : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q) :
    Flow (generator (z.table r h n m g q)) :=
  table_flow (z.dense r h g hn hm hq) (z.equivariant r h _ _ _ _)

end Stage

end CoulombDynamics.FinalTime
