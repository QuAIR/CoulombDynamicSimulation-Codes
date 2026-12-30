module

public import CoulombDynamics.Returns.Consequences.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Touched records at the algorithmic clock and at higher accuracy
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Model

variable {g C n m n₀ K : ℕ} {P : Parameters} {b : Picture} {c ε₀ D ε h t : ℝ}
    {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {e : Record m g ↪ Bits U} {p q : Program (Wires n U W)} {l : Timeline (Wires n U W)}

namespace Response

variable (R : Response g C c ε₀ n₀ D) (hn : n₀ ≤ n) (hm : 1 ≤ m)
    (hcap : 2*n ≤ g*modes m) (hp : P.Admissible n C)

include R hn hm hcap hp

theorem algorithm_touch (he : 0 ≤ ε) (he' : ε ≤ ε₀)
    (hs : AtCut e p (target b P t) ε)
    (hf : AtCut e (p++q) (target b P (t+algorithm n (P.cutoff m))) ε) :
    Touch q (D*ε*(n:ℝ)^(2/3:ℝ)) := by
  have hn₂ : 2 ≤ n := R.1.2.2.2.1.trans hn
  have hn' : 1 ≤ n := by omega
  have hnp : 0 < (n:ℝ) := by positivity
  have hΛ := P.cutoff_pos hm
  have hpos := algorithm_pos hn' hΛ
  obtain ⟨_,_,hfit,_⟩ := R.1.2.2.2.2 n m hn hm hcap P hp
  have hbound := R.2.2.2 n m hn hm hcap P hp ε he he' b U W e t _ hpos
    (by linarith) p q hs hf
  have hsig := signal_algorithm hn' hΛ
  have hexp : (n:ℝ)^(2/3:ℝ) * ((n:ℝ)^(2/3:ℝ))^2 = (n:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast hnp.le,← Real.rpow_add hnp]
    norm_num
  apply touch_of_bound
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ((n:ℝ)^(2/3:ℝ))^2)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsig 2)
    (Nat.cast_nonneg _)).trans (hbound.trans_eq ?_)
  rw [mul_assoc (D*ε),hexp]

/-- The untouched fraction is at most D ε n^(-1/3) on every segment. -/
theorem algorithm_uniform (he : 0 ≤ ε) (he' : ε ≤ ε₀)
    (hgaps : l.gaps = List.replicate K (algorithm n (P.cutoff m))) (hl : ReturnsAt e b P ε l) :
    ∀ z ∈ l, Touch z.gates (D*ε*(n:ℝ)^(2/3:ℝ)) := by
  intro z hz
  obtain ⟨u,r,hs,hf⟩ := hl.segment hz
  have hz' : z.gap ∈ l.gaps := List.mem_map_of_mem hz
  rw [hgaps] at hz'
  rw [List.eq_of_mem_replicate hz'] at hf
  exact R.algorithm_touch hn hm hcap hp he he' hs hf

/-- The positive-step version also covers exact return requests. -/
theorem accurate_interval (he : 0 ≤ ε) (he' : ε ≤ ε₀)
    (hh : 0 < h) (hd : spacing n (P.cutoff m) (2*D*ε) ≤ h) (hL : h ≤ c*P.side/n)
    (hs : AtCut e p (target b P t) ε) (hf : AtCut e (p++q) (target b P (t+h)) ε) :
    n ≤ 4*q.length := by
  have hn₂ : 2 ≤ n := R.1.2.2.2.1.trans hn
  have hn' : 1 ≤ n := by omega
  have hD := R.2.1
  have hlim : 2*D*ε ≤ (n:ℝ) :=
    (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 2*D)).trans
      (R.2.2.1.trans (by exact_mod_cast hn'))
  have hsig := (spacing_sq_iff hn' (P.cutoff_pos hm) hh.le (by positivity) hlim).mp hd
  have hb := R.2.2.2 n m hn hm hcap P hp ε he he' b U W e t h hh hL p q hs hf
  have hs' := signal_pos hn' hm P hh
  have ht : (q.untouchedRecords.card:ℝ) ≤ (n:ℝ)/2 := by
    refine le_of_mul_le_mul_right (hb.trans ?_) (by positivity : 0 < (signal n (P.cutoff m) h)^2)
    calc
      _ = (n:ℝ)/2 * (2*D*ε*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsig (by positivity)
  have ht' : 2 * q.untouchedRecords.card ≤ n := by
    exact_mod_cast (show 2*(q.untouchedRecords.card:ℝ) ≤ n by linarith)
  have := Program.card_untouched q
  omega

/-- For positive error, the accuracy threshold is itself positive. -/
theorem accurate_floor (he : 0 < ε) (he' : ε ≤ ε₀) (b : Picture) (e : Record m g ↪ Bits U) :
    Floor (W:=Wires n U W) (fun t p => AtCut e p (target b P t) ε) n
      (spacing n (P.cutoff m) (2*D*ε)) (c*P.side/n) := by
  intro t h p q hd hL hs hf
  have hn₂ : 2 ≤ n := R.1.2.2.2.1.trans hn
  have hD := R.2.1
  exact R.accurate_interval hn hm hcap hp he.le he'
    ((spacing_pos (by omega : 1 ≤ n) _ (by positivity)).trans_le hd) hd hL hs hf

theorem accurate_uniform (he : 0 < ε) (he' : ε ≤ ε₀)
    (hd : max (Real.sqrt (2*D*ε) * (n:ℝ)^(-7/6:ℝ) / P.cutoff m)
      (2*D*ε * (n:ℝ)^(-8/3:ℝ)) ≤ h) (hL : h ≤ c*P.side/n)
    (hgaps : l.gaps = List.replicate K h) (hl : ReturnsAt e b P ε l) :
    (∀ z ∈ l, n ≤ 4*z.gates.length) ∧ n*K ≤ 4*l.word.length :=
  (R.accurate_floor (W:=W) hn hm hcap hp he he' b e).uniform hl hgaps hd hL

end Response
end CoulombDynamics.Returns
