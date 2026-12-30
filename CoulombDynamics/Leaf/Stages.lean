module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Mesh
public import CoulombDynamics.Leaf.Sliced
public import CoulombDynamics.Leaf.Addressed
public import CoulombDynamics.Endpoints.ScanLeaf

/-!
# Uniform segment families at the physical stages

The clamped inverse box length, when positive, is at least one grid
unit. This gives the time-grid bound in the bare stage without a
lower bound on the input density.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Frame CoulombDynamics.Model
open CoulombDynamics.Partition

namespace Rates

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

def Inner (z : FinalTime.Stage) (m J q : ℕ) : Type :=
  match z with
  | .bare => BarePaths m q
  | .rotation | .central => Paths m J q

def Fields (z : FinalTime.Stage) (m J q : ℕ) : Type :=
  match z with
  | .bare => Tape.Initial m q
  | .rotation | .central => Tape.High m J q

variable (z : FinalTime.Stage) (m J q : ℕ)

instance : Fintype (Inner z m J q) := by cases z <;> simp only [Inner] <;> infer_instance
instance : DecidableEq (Inner z m J q) := by cases z <;> simp only [Inner] <;> infer_instance
instance : Fintype (Fields z m J q) := by cases z <;> simp only [Fields] <;> infer_instance
instance : Execution.Address (Fields z m J q) := by cases z <;> simp only [Fields] <;> infer_instance
instance : DecidableEq (Fields z m J q) := by cases z <;> simp only [Fields] <;> infer_instance

def read : Bits (Fields z m J q) ≃ Inner z m J q :=
  match z with
  | .bare => Tape.initial m q
  | .rotation | .central => Tape.high m J q

abbrev Address (s w : ℕ) := Tape.Whole s w q (Fields z m J q)

def parse (s w : ℕ) :
    Bits (Address z m J q s w) ≃ Fin (2^s) × GroupPaths w q (Inner z m J q) :=
  Tape.whole s w q (read z m J q)

variable {m J q} {n g b f W w H : ℕ} {p : Parameters} {T : ℝ}
  (r : ScalarSample p T b) (h : 0 < r.beta)

theorem inverse_ge : unitError b ≤ (r.box h).side⁻¹ := by
  have he := h
  rw [ScalarSample.box_inverse, ScalarSample.beta, DyadicSample.down_code, gridValue, unitError]
  rw [ScalarSample.beta, DyadicSample.down_code, gridValue] at he
  have hp : 0 < (2:ℝ)^b := by positivity
  have hz : (0:ℤ) < max 0 (r.inverse.code-1) := by
    rw [lt_div_iff₀ hp,zero_mul] at he
    exact_mod_cast he
  apply div_le_div_of_nonneg_right _ hp.le
  exact_mod_cast Int.add_one_le_of_lt hz

variable {V : Type} [DecidableEq V] (C : Catalog (Label n r.Replica) V) (e : Fin W ↪ V)
  (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 32 ≤ q) (hW : f*W ≤ 8*r.records n) (hw : W ≤ w)

def family :
    Family (Config n m g) (GroupPaths w q (Inner z m (bandsNeeded n m) q))
      (rate z w m q) (speed z w n m q b) (z.span r h n m q)
      (C.generator e f (z.table r h n m g q)) := by
  have hN : 1 ≤ recordCount n r.Replica := le_trans (by decide) (r.coarse.size_lower hn)
  have hJ := bandsNeeded_pos n m
  have hc := energy_coverage (n:=n) (m:=m) (g:=g) r.kappa_nonneg r.kappa_bound
    (chosenScale_ge hN hJ m q)
  cases z with
  | bare =>
    exact C.bareFamily e _ r.table hm hN hW hw (by omega) r.kappa_nonneg r.kappa_bound
      (inverse_ge r h) _
  | rotation =>
    exact C.rotationFamily e _ r.table hm hN hW hw (r.box_window h) hq hJ hc
  | central =>
    exact C.centralFamily e _ r.table hm hN hW hw (r.box_window h) hq hJ hc
      r.kappa_nonneg r.kappa_bound _

end Rates
end CoulombDynamics.Leaf
