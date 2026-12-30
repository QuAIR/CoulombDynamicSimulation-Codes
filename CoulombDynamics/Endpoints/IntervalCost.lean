module

public import CoulombDynamics.Endpoints.Mode

/-!
# An explicit local specification with all resource parameters

The frequency controls the permitted interval length. The second
polynomial bounds the per-call gates, live bits, depth and prefactor
in the error estimate.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead

variable {n m g b C L Q a q : ℕ} {p : Parameters} {T ε t : ℝ}

def timeBits : Overhead := 131+20*input

theorem scheduleBits_le (h : Tuned C a L Q) (hb : b ≤ Q) (hq : q ≤ Q) :
    scheduleBits C L b q ≤ timeBits Q := by
  have hl := h.index
  have hs := h.labels
  change 2*scaleBits C L q+2*(L+b)+3 ≤ 131+20*Q
  unfold scaleBits
  omega

def clockBits (r : Overhead) : Overhead :=
  let w := timeBits
  let u := Mode.frequencyBits r
  u+w+2+(w+(u+w+2))

theorem clockBits_eq (r : Overhead) (Q : ℕ) :
    clockBits r Q = partBits (timeBits Q) (Mode.frequencyBits r Q) := rfl

def Stage.localStep (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta) (q C Q : ℕ)
    (S : (Config n m g → ℂ) → Prop) (v : Mode) (f u : Overhead) : Prop :=
  LocalSteps S (generator (z.table r h n m g q)) (z.span r h n m q)
    (v.frequency f Q n) (clockBits f Q) (segmentError u Q (r.records n))
    (v.storage n * u Q) ((n:ℝ) * u Q) (v.levels C n Q * u Q)

def stageRate (C : ℕ) (f u : Overhead) := Mode.countRate C f * u

def Mode.total (v : Mode) (y : ℕ) (n m : ℕ) (p : Parameters) (T : ℝ) (copies : ℕ) : ℝ :=
  (y:ℝ) * v.scans n * budget n m p T * copies

theorem Mode.total_nonneg (v : Mode) (y n m : ℕ) (p : Parameters) (ht : 0 ≤ T) (l : ℕ) :
    0 ≤ v.total y n m p T l := by
  have hb : 0 ≤ budget n m p T := zero_le_one.trans (budget_ge _ _ _ ht)
  unfold total
  positivity

theorem Mode.total_le (v : Mode) (f u : Overhead) (hn : 1 ≤ n) (ht : 0 ≤ t)
    (hT : 0 ≤ T) (ht' : t ≤ normalization C Q * budget n m p T) (l : ℕ) :
    (subdivisions (v.frequency f Q n) t : ℝ) * (l * (u Q : ℝ)) ≤
      v.total (stageRate C f u Q) n m p T l := by
  refine (mul_le_mul_of_nonneg_right (v.count_bound f hn ht hT ht') (by positivity)).trans_eq ?_
  rw [total,stageRate,times_eval,Nat.cast_mul]
  ring

theorem Mode.depth_le (v : Mode) (f u : Overhead) (hn : 1 ≤ n) (ht : 0 ≤ t)
    (hT : 0 ≤ T) (ht' : t ≤ normalization C Q * budget n m p T) (l : ℕ) :
    subdivisions (v.frequency f Q n) t * (l * u Q) ≤
      ⌊v.total (stageRate C f u Q) n m p T l⌋₊ := by
  apply Nat.le_floor
  push_cast
  exact v.total_le f u hn ht hT ht' l

end CoulombDynamics.FinalTime
