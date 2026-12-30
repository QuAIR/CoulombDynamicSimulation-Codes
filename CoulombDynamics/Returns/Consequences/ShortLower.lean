module

public import CoulombDynamics.Returns.Consequences.Sharp
public import CoulombDynamics.Returns.Consequences.ShortSpacing

/-!
# A detectable step strictly below the fixed-error scale

The prescribed error is 1/n and the total duration is one. All conclusions
about the lower bound are independent of a simulation algorithm.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Short

open Execution Model

variable {g C n m n₀ : ℕ} {P : Parameters} {b : Picture} {c ε₀ D : ℝ}
    {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {e : Record m g ↪ Bits U} {l : Timeline (Wires n U W)}

def gaps (n : ℕ) := List.replicate (count n) (gap n)

theorem scale (R : Response g C c ε₀ n₀ D) (hg : 0 < g)
    (hn : start n₀ D ε₀ ≤ n) (hp : P.Admissible n C) (hΛ : P.cutoff m = n) :
    2 ≤ n ∧ 1 ≤ m ∧ 2*n ≤ g*modes m ∧ 1/(n:ℝ) ≤ ε₀ ∧
    (gaps n).sum = 1 ∧ 0 < gap n ∧
    spacing n (P.cutoff m) (2*D*(1/n)) ≤ coefficient D * (n:ℝ)^(-8/3:ℝ) ∧
    coefficient D * (n:ℝ)^(-8/3:ℝ) ≤ gap n ∧
    gap n < detection n (P.cutoff m) ∧
    detection n (P.cutoff m) ≤ algorithm n (P.cutoff m) ∧
    algorithm n (P.cutoff m) ≤ c*P.side/n := by
  obtain ⟨hs,he,hd⟩ := large hn R.2.1 R.1.2.1 R.1.2.2.2.1
  have hn₂ := R.1.2.2.2.1.trans hs
  have hn' : 1 ≤ n := by omega
  obtain ⟨hm,hcap⟩ := packed hn' hg hΛ
  obtain ⟨_,hdu,hL,_⟩ := R.1.2.2.2.2 n m hs hm hcap P hp
  have hk := count_pos hn'
  refine ⟨hn₂,hm,hcap,he,?_,by unfold gap; positivity,?_,hd,?_,hdu,?_⟩
  · rw [gaps,List.sum_replicate,nsmul_eq_mul,duration hn']
  · rw [hΛ]
    exact threshold hn' R.2.1
  · rw [hΛ]
    exact (clocks hn₂).1
  linarith [algorithm_pos hn' (P.cutoff_pos hm)]

theorem floor (R : Response g C c ε₀ n₀ D) (hg : 0 < g)
    (hn : start n₀ D ε₀ ≤ n) (hp : P.Admissible n C) (hΛ : P.cutoff m = n)
    (hl : l.gaps = gaps n) (hr : ReturnsAt e b P (1/(n:ℝ)) l) :
    (∀ z ∈ l, n ≤ 4*z.gates.length) ∧ (n:ℝ)^(7/2:ℝ)/4 ≤ l.word.length := by
  obtain ⟨hn₂,hm,hcap,he,_,_,ha,hd,hd',hu,hL⟩ := scale R hg hn hp hΛ
  have hs : n₀ ≤ n := (le_max_left _ _).trans hn
  obtain ⟨ht,hw⟩ := R.accurate_uniform hs hm hcap hp (by positivity) he
    (ha.trans hd) (hd'.le.trans (hu.trans hL)) hl hr
  refine ⟨ht,?_⟩
  rw [div_le_iff₀ (by norm_num),mul_comm _ (4:ℝ)]
  exact (total_bounds (by omega : 1 ≤ n)).1.trans (by exact_mod_cast hw)

/-- This lower endpoint needs neither an upper routine nor an assumed
detector. The ceiling in the output count is part of the definition. -/
theorem lower (g C : ℕ) (hg : 0 < g) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → ∀ P : Parameters, P.Admissible n C → P.cutoff m = n →
      (gaps n).sum = 1 ∧ 0 < gap n ∧ gap n < detection n (P.cutoff m) ∧
      ∀ b : Picture, ∀ (U W : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W],
      ∀ (e : Record m g ↪ Bits U) (l : Timeline (Wires n U W)), l.gaps = gaps n →
        ReturnsAt e b P (1/(n:ℝ)) l →
        (∀ z ∈ l, n ≤ 4*z.gates.length) ∧ (n:ℝ)^(7/2:ℝ)/4 ≤ l.word.length := by
  obtain ⟨c,ε₀,n₀,D,R⟩ := response_exists g C hg
  refine ⟨start n₀ D ε₀,?_⟩
  intro n m hn P hp hΛ
  obtain ⟨_,_,_,_,ht,hpos,_,_,hd,_⟩ := scale R hg hn hp hΛ
  refine ⟨ht,hpos,hd,?_⟩
  intro b U W _ _ _ _ e l hl hr
  exact floor R hg hn hp hΛ hl hr

end CoulombDynamics.Returns.Short
