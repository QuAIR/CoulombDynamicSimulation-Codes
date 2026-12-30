module

public import CoulombDynamics.Returns.ExampleSpeed
public import CoulombDynamics.Returns.Periods

/-!
# Cost of the two equal-count schedules
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Example

open Execution Model

variable {s g C n₀ : ℕ} {P : Parameters} {ε c ε₀ : ℝ} {r : Overhead}

def uniformLog (s : ℕ) (ε : ℝ) := outputLog (s^6) (s^11) 1 ε (s^15)
def clusterLog (s : ℕ) (ε : ℝ) := outputLog (s^6) (s^11) 1 (ε/2) (s^12)

theorem uniform_cost (hsolve : FinalTime.FermionBound g C r)
    (hr : LowerRange g C c ε₀ n₀) (hg : 1 ≤ g)
    (hs : 2 ≤ s) (hn : n₀ ≤ s^6) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε ≤ ε₀) (b : Picture) :
    let j := uniformLog s ε
    Sandwich P (s^6) (s^11) g b ε (uniform s) (r j)
      ((s:ℝ)^21/4) (2*(overhead r j:ℝ)*(s:ℝ)^21) := by
  have hd := (gap_order hs).2.1
  have hu := (gap_order hs).2.2
  rw [← detect hs hp] at hd
  rw [← algo hs hp] at hu
  have hx := uniform_comparison hsolve hr hn (Nat.succ_le_of_lt (by positivity)) (packing hs hg) ha b he he'
    (show 1 ≤ s^15 from Nat.succ_le_of_lt (by positivity)) hd hu
  dsimp only at hx
  rw [uniform_time hs,Nat.cast_pow,Nat.cast_pow] at hx
  unfold uniformLog uniform
  apply hx.weaken <;> exact le_of_eq (by ring)

theorem cluster_timeline (hsolve : FinalTime.FermionBound g C r)
    (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε < 1/2)
    (hclose : constant C/(s:ℝ)^6 ≤ ε/2) (b : Picture) :
    let j := clusterLog s ε
    ∃ l : Run (s^6) (s^11) g (r j + 1),
      l.gaps = blocks s ∧ (∀ z ∈ l, 1 ≤ z.gates.length) ∧
      CleanReturns (recordCode (s^11) g) b P ε l ∧
      (l.word.length:ℝ) ≤ (2*(overhead r j:ℝ)+1)*(s:ℝ)^18 := by
  intro j
  have hn : 1 ≤ s^6 := Nat.succ_le_of_lt (by positivity)
  have hm : 1 ≤ s^11 := Nat.succ_le_of_lt (by positivity)
  have hk : 1 ≤ s^12 := Nat.succ_le_of_lt (by positivity)
  obtain ⟨hd,hd'⟩ := per_cut hk (by positivity : 0 < ε/2) (by linarith)
  have hj := outputLog_sufficient (s^6) (s^11) (by norm_num : (0:ℝ) ≤ 1)
    (by positivity : 0 < ε/2) hk
  have hi := intervals hsolve b hn hm ha hd hd' hj
  have herr : (↑(s^12 : ℕ):ℝ)*(ε/2 / (↑(s^12 : ℕ):ℝ)) +
      count s * smallGap s * speed P (s^6) (s^11) g ≤ ε := by
    rw [mul_div_cancel₀ _ (by positivity : (↑(s^12 : ℕ):ℝ) ≠ 0)]
    linarith [span_error g hs hp ha]
  obtain ⟨l,hl,hz,hc,hcost⟩ := hi.clustered (by unfold period; positivity : 0 < period s)
    (period_time hs).le (small_pos hs).le hd.le herr
  refine ⟨l,hl,hz,hc,hcost.trans ?_⟩
  have ht := tight_bound P (overhead r j) (s^12) hn hm (algo hs hp).symm.le
  have heq : (count s:ℝ)+1 = (s:ℝ)^3 := by exact_mod_cast count_add_one hs
  have hpow : (s:ℝ)^15 ≤ (s:ℝ)^18 := pow_le_pow_right₀ (scale_pos hs).le (by decide)
  refine (add_le_add ht le_rfl).trans ?_
  rw [heq]
  push_cast
  linarith

theorem cluster_floor (hr : LowerRange g C c ε₀ n₀) (hg : 1 ≤ g)
    (hs : 2 ≤ s) (hn : n₀ ≤ s^6) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε ≤ ε₀) (b : Picture)
    {D W : Type} [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]
    (e : Record (s^11) g ↪ Bits D) (l : Timeline (Wires (s^6) D W))
    (hl : l.gaps = blocks s) (hret : ReturnsAt e b P ε l) :
    s^18 ≤ 4*l.word.length := by
  obtain ⟨_,_,_,_,h⟩ := hr
  obtain ⟨hd,hdu,hu,hf⟩ := h _ _ hn (Nat.succ_le_of_lt (by positivity)) (packing hs hg) P ha
  rw [algo hs hp] at hdu hu
  have hbound : period s ≤ c * P.side / (↑(s^6:ℕ):ℝ) := by linarith
  have hc := (hf ε he.le he' b D W e).blocks hret hl
    (by rw [cluster_sum]; exact hdu) (by rw [cluster_sum]; exact hbound)
  rw [← pow_add] at hc
  exact hc

end CoulombDynamics.Returns.Example
