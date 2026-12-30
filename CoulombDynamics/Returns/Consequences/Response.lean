module

public import CoulombDynamics.Endpoints.Lower
public import CoulombDynamics.Returns.Consequences.Clocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Accuracy-sensitive lower bounds from the physical detector

The same constants give the fixed-error range, the untouched-record
estimate and the gate count at every positive step, including steps
shorter than the detection scale.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Model

variable {g C n m n₀ K : ℕ} {P : Parameters} {b : Picture} {c ε₀ D ε h t : ℝ}
    {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {e : Record m g ↪ Bits U} {p q : Program (Wires n U W)} {l : Timeline (Wires n U W)}

/-- One choice of constants works before the instance, picture, data
encoding, workspace and actual requests are selected. -/
def Response (g C : ℕ) (c ε₀ : ℝ) (n₀ : ℕ) (D : ℝ) : Prop :=
  LowerRange g C c ε₀ n₀ ∧ 0 < D ∧ 2*D*ε₀ ≤ 1 ∧
  ∀ n m : ℕ, n₀ ≤ n → 1 ≤ m → 2*n ≤ g*modes m →
  ∀ P : Parameters, P.Admissible n C →
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ b : Picture,
  ∀ (U W : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W],
  ∀ (e : Record m g ↪ Bits U) (t h : ℝ), 0 < h → h ≤ c*P.side/n →
  ∀ p q : Program (Wires n U W), AtCut e p (target b P t) ε →
    AtCut e (p++q) (target b P (t+h)) ε →
    (q.untouchedRecords.card:ℝ) * (signal n (P.cutoff m) h)^2 ≤ D*ε*(n:ℝ)^2

theorem response_exists (g C : ℕ) (hg : 0 < g) :
    ∃ (c ε₀ : ℝ) (n₀ : ℕ) (D : ℝ), Response g C c ε₀ n₀ D := by
  obtain ⟨c,a,B,r,hc,ha,_,hw⟩ := Fermion.physical_witness g C hg
  let r' := packingSize g ⌈1/(c/2)⌉₊
  let δ := min (1/4) (tolerance a B)
  have hd : 0 < δ := lt_min (by norm_num) (tolerance_pos ha B)
  have ht : δ ≤ tolerance a B := min_le_right _ _
  refine ⟨c,δ,max 2 (max r r'),40/a^2,?_,by positivity,?_,?_⟩
  · refine ⟨hc,hd,(min_le_left _ _).trans_lt (by norm_num),le_max_left _ _,?_⟩
    intro n m hn hm hcap P hp
    have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
    have hnr : r ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hnr' : r' ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    refine ⟨detection_pos (by omega) _,detection_le_algorithm (by omega) (P.cutoff_pos hm),
      (algorithm_fits P (c:=c/2) (by positivity) hnr' hcap).trans_eq (by ring),?_⟩
    have hw' : Signals P n m g a B (c * P.side / n) :=
      fun b t h h₁ h₂ => hw n m hnr hm hcap P hp h h₁ h₂ b t
    intro ε he he' b U W _ _ _ _ e
    exact hw'.floor hn₂ hm ha he (he'.trans ht) e b
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    convert (tolerance_le hd.le ht).1 using 1
    ring
  intro n m hn hm hcap P hp ε he he' b U W _ _ _ _ e t h hh hL p q hs hf
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hnr : r ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  exact interval_untouched b P t h hn₂
    (by have := P.cutoff_pos hm; unfold signal; positivity) ha he (he'.trans ht)
    (hw n m hnr hm hcap P hp h hh hL b t) hs hf

/-- Three equivalent ways to charge a segment, with a common allowance
for records which may have been left untouched. -/
def Touch (q : Program (Wires n U W)) (r : ℝ) : Prop :=
  (q.untouchedRecords.card:ℝ) ≤ r ∧
  (n:ℝ)-r ≤ q.touched.card ∧ max ((n:ℝ)-r) 0 / 2 ≤ q.length

omit [Fintype U] [Fintype W] in
theorem touch_of_bound {r : ℝ} (hk : (q.untouchedRecords.card:ℝ) ≤ r) : Touch q r := by
  have hsum : q.untouchedRecords.card + q.touched.card = n := by
    rw [Program.untouchedRecords,Finset.card_compl_add_card,Fintype.card_fin]
  have hsum' : (q.untouchedRecords.card:ℝ) + q.touched.card = n := by exact_mod_cast hsum
  have htouch : (n:ℝ)-r ≤ q.touched.card := by linarith
  refine ⟨hk,htouch,?_⟩
  rw [div_le_iff₀ (by norm_num),max_le_iff,mul_comm]
  exact ⟨htouch.trans (by exact_mod_cast Program.card_touched q),by positivity⟩

theorem signal_pos (hn : 1 ≤ n) (hm : 1 ≤ m) (P : Parameters) (hh : 0 < h) :
    0 < signal n (P.cutoff m) h := by
  have := P.cutoff_pos hm
  unfold signal
  positivity

theorem Response.interval (R : Response g C c ε₀ n₀ D)
    (hn : n₀ ≤ n) (hm : 1 ≤ m) (hcap : 2*n ≤ g*modes m) (hp : P.Admissible n C)
    (he : 0 ≤ ε) (he' : ε ≤ ε₀) (hh : 0 < h) (hL : h ≤ c*P.side/n)
    (hs : AtCut e p (target b P t) ε) (hf : AtCut e (p++q) (target b P (t+h)) ε) :
    Touch q (D*ε*(n:ℝ)^2 / (signal n (P.cutoff m) h)^2) := by
  have hn₂ : 2 ≤ n := R.1.2.2.2.1.trans hn
  have := signal_pos (by omega : 1 ≤ n) hm P hh
  apply touch_of_bound
  rw [le_div_iff₀ (by positivity)]
  exact R.2.2.2 n m hn hm hcap P hp ε he he' b U W e t h hh hL p q hs hf

/-- Both adjacent prefix tests are recovered from the original timeline. -/
theorem ReturnsAt.segment (hl : ReturnsAt e b P ε l) {z : Segment (Wires n U W)} (hz : z ∈ l) :
    ∃ t p, AtCut e p (target b P t) ε ∧ AtCut e (p++z.gates) (target b P (t+z.gap)) ε := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hz
  have ha := Timeline.Along.right hl
  exact ⟨_,_,ha.start,ha.tail.start⟩

end CoulombDynamics.Returns
