module

public import CoulombDynamics.Returns.Lower
public import CoulombDynamics.Fermion.Witness

/-!
# Per-interval lower bounds for the finite Coulomb model

The small constants and threshold are fixed before the charge distribution,
cutoff, measurement convention, interval, physical wire encoding, amount
of workspace and actual circuit are quantified.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Model

/-- Uniform constraints for both forms of the lower bound. -/
def LowerRange (g C : ℕ) (c ε₀ : ℝ) (n₀ : ℕ) : Prop :=
  0 < c ∧ 0 < ε₀ ∧ ε₀ < 1/2 ∧ 2 ≤ n₀ ∧
  ∀ n m : ℕ, n₀ ≤ n → 1 ≤ m → 2*n ≤ g * modes m →
  ∀ P : Parameters, P.Admissible n C →
    let d := detection n (P.cutoff m)
    let u := algorithm n (P.cutoff m)
    let L := c * P.side / n
    0 < d ∧ d ≤ u ∧ u ≤ L/2 ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ b : Picture,
    ∀ (D W : Type) [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W],
    ∀ e : Record m g ↪ Bits D,
      Floor (W:=Wires n D W) (fun t p => AtCut e p (target b P t) ε) n d L

/-- The wave packet, the subsystem measurement and the clock estimates
are instantiated together. No witness is an input to this theorem. -/
theorem lowerRange_exists (g C : ℕ) (hg : 0 < g) :
    ∃ (c ε₀ : ℝ) (n₀ : ℕ), LowerRange g C c ε₀ n₀ := by
  obtain ⟨c,a,B,r,hc,ha,_,hw⟩ := Fermion.physical_witness g C hg
  let r' := packingSize g ⌈1/(c/2)⌉₊
  refine ⟨c, min (1/4) (tolerance a B), max 2 (max r r'), hc,
    lt_min (by norm_num) (tolerance_pos ha B),
    (min_le_left _ _).trans_lt (by norm_num), le_max_left _ _, ?_⟩
  intro n m hn hm hpack P hp
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hnr : r ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnr' : r' ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hw' : Signals P n m g a B (c * P.side / n) :=
    fun b t h h₁ h₂ => hw n m hnr hm hpack P hp h h₁ h₂ b t
  refine ⟨detection_pos (by omega) _, detection_le_algorithm (by omega) (P.cutoff_pos hm),
    ?_, ?_⟩
  · exact (algorithm_fits P (c:=c/2) (by positivity) hnr' hpack).trans
      (le_of_eq (by ring))
  · intro ε he hε b D W _ _ _ _ e
    exact hw'.floor hn₂ hm ha he (hε.trans (min_le_right _ _)) e b

/-- Theorem 2, lower half. Every interval costs at least n/4 gates,
and a single fixed word therefore costs at least nK/4. -/
theorem lowerPerInterval (g C : ℕ) (hg : 0 < g) :
    ∃ (c ε₀ : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < ε₀ ∧ ε₀ < 1/2 ∧ 2 ≤ n₀ ∧
    ∀ n m : ℕ, n₀ ≤ n → 1 ≤ m → 2*n ≤ g * modes m →
    ∀ P : Parameters, P.Admissible n C →
    ∀ h ε : ℝ, detection n (P.cutoff m) ≤ h → h ≤ c * P.side / n →
      0 ≤ ε → ε ≤ ε₀ → ∀ (K : ℕ) (b : Picture),
    ∀ (D W : Type) [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W],
    ∀ (e : Record m g ↪ Bits D) (l : Timeline (Wires n D W)),
      l.gaps = List.replicate K h → ReturnsAt e b P ε l →
      (∀ z ∈ l, n ≤ 4*z.gates.length) ∧ n*K ≤ 4*l.word.length := by
  obtain ⟨c,ε₀,n₀,hc,he,he',ht,hf⟩ := lowerRange_exists g C hg
  refine ⟨c, ε₀, n₀, hc, he, he', ht, ?_⟩
  intro n m hn hm hpack P hp h ε hd hL hε htol K b D W _ _ _ _ e l hgaps hl
  obtain ⟨_,_,_,fact⟩ := hf n m hn hm hpack P hp
  exact (fact ε hε htol b D W e).uniform hl hgaps hd hL

/-- Corollary 10, lower half. Short gaps are charged only through
disjoint completed blocks. The unfinished suffix costs at most one
unit of effective output count. -/
theorem irregularLower (g C : ℕ) (hg : 0 < g) :
    ∃ (c ε₀ : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < ε₀ ∧ ε₀ < 1/2 ∧ 2 ≤ n₀ ∧
    ∀ n m : ℕ, n₀ ≤ n → 1 ≤ m → 2*n ≤ g * modes m →
    ∀ P : Parameters, P.Admissible n C →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ b : Picture,
    ∀ (D W : Type) [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W],
    ∀ (e : Record m g ↪ Bits D) (l : Timeline (Wires n D W)),
      (∀ h ∈ l.gaps, 0 < h ∧ h ≤ c * P.side / (2*n)) → ReturnsAt e b P ε l →
      n * (effective (detection n (P.cutoff m)) l.gaps - 1) / 8 ≤ (l.word.length:ℝ) := by
  obtain ⟨c,ε₀,n₀,hc,he,he',ht,hf⟩ := lowerRange_exists g C hg
  refine ⟨c, ε₀, n₀, hc, he, he', ht, ?_⟩
  intro n m hn hm hpack P hp ε hε htol b D W _ _ _ _ e l hgaps hl
  obtain ⟨hd,hdu,hu,fact⟩ := hf n m hn hm hpack P hp
  apply (fact ε hε htol b D W e).irregular hd (hdu.trans hu) hl
  intro h hh
  obtain ⟨h₁,h₂⟩ := hgaps h hh
  exact ⟨h₁,h₂.trans (le_of_eq (by ring))⟩

end CoulombDynamics.Returns
