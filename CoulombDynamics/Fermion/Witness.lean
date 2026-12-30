module

public import CoulombDynamics.Fermion.Gains

/-!
# Physical witness for the interval lower bound

The constants are independent of the side length, momentum cutoff, fixed
sources, interval and picture. The initial variance and the final second
moment are bounded for the same one-particle observable. The state is
guaranteed to be alternating at the start of the tested interval.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open CoulombDynamics.Model (Parameters Picture Record Config modes signal step)

namespace CoulombDynamics.Fermion

variable {n m g C : ℕ} {p : Parameters} {h : ℝ}

theorem detector_exists (hg : 0 < g) (hn : (2 * spacing g)^3 ≤ n) (hm : 1 ≤ m)
    (hcap : 2*n ≤ g * modes m) (hp : p.Admissible n C)
    (hh : 0 < h) (ht : h ≤ (fraction g C ^ 2 / 4) * p.side / n) :
    ∃ (k W : ℕ) (D : Companions n m g k), 0 < W ∧ D.Fits W ∧
      gain g * fraction g C * signal n (p.cutoff m) h ≤
        orbitalMean D.observable (evolving p (slater D.occ) h) ∧
      2 * responseScale p n C W * h ≤ 2 * loss C * spacing g * signal n (p.cutoff m) h := by
  have hδ := fraction_pos hg C
  have hδ' := fraction_small g C
  obtain ⟨d,H⟩ := sizes_exist hg hn hm hcap
  obtain ⟨r,L⟩ := width_exists H hδ (by linarith) hh ht
  have hW : 0 < 4*r := Nat.mul_pos (by decide) L.positive
  obtain ⟨P⟩ := packing_exists hg hcap H.count hW L.cutoff
  obtain ⟨D,hfit,hlinear⟩ :=
    P.favorable_center H.two_count hh.le (L.coherence H hh hδ hδ')
  have hmean := (L.mean_gain H hh).trans
    ((sub_le_sub hlinear le_rfl).trans
      (D.detector_mean hfit hp hW ⟨0,H.positive⟩ hh.le))
  exact ⟨_, _, D, hW, hfit, hmean, L.change_le H hh⟩

/-- The signed expectation and operator bound in the interaction picture.
The second estimate tests every unit vector of the alternating subspace. -/
theorem signed (hg : 0 < g) (hn : (2 * spacing g)^3 ≤ n) (hm : 1 ≤ m)
    (hcap : 2*n ≤ g * modes m) (hp : p.Admissible n C)
    (hh : 0 < h) (ht : h ≤ (fraction g C ^ 2 / 4) * p.side / n) :
    let S := signal n (p.cutoff m) h
    ∃ (u : Fin n → Record m g → ℂ) (o : OrbOp m g),
      OrthonormalList u ∧ o.IsHermitian ∧ ‖o‖ ≤ 1 ∧
      (∀ t : ℝ, orbitalMean o (Model.free p t *ᵥ slater u) = 0) ∧
      gain g * fraction g C * S ≤ orbitalMean o (evolving p (slater u) h) ∧
      ∀ ψ : State n m g, Alternating ψ → mass ψ = 1 →
        ampNorm (observableChange p o ψ h) ≤ 2 * loss C * spacing g * S := by
  obtain ⟨k,W,D,hW,hfit,hmean,hscale⟩ := detector_exists hg hn hm hcap hp hh ht
  refine ⟨D.occ, D.observable, D.normalized, D.observable_hermitian, D.observable_norm,
    ?_, hmean, fun ψ ha hψ => (D.detector_change hfit hp hW ha hψ hh.le).trans hscale⟩
  intro t
  rw [orbitalMean, ← pair_unitary (Model.free_unitary p (-t)), free_cancel, free_liftOne,
    D.free_mean_zero, Complex.zero_re]

/-- A signed one-particle signal on every sufficiently short interval.
No assumption on a minimum detectable time enters the construction. -/
theorem physical_witness (g C : ℕ) (hg : 0 < g) :
    ∃ (c a B : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < a ∧ 0 < B ∧
      ∀ n m : ℕ, n₀ ≤ n → 1 ≤ m → 2*n ≤ g * modes m →
      ∀ p : Parameters, p.Admissible n C →
      ∀ h : ℝ, 0 < h → h ≤ c * p.side / n →
      ∀ b : Picture, ∀ t : ℝ,
      let S := signal n (p.cutoff m) h
      let V := step b p t h
      ∃ (ψ : Config n m g → ℂ) (o : Matrix (Record m g) (Record m g) ℂ),
        Alternating ψ ∧ pair ψ ψ = 1 ∧ o.IsHermitian ∧ ‖o‖ ≤ 1 ∧
        pair ψ (liftOne o ψ) = 0 ∧ mass (liftOne o ψ) ≤ n ∧
        a * S ≤ (pair (V *ᵥ ψ) (liftOne o (V *ᵥ ψ))).re ∧
        mass (liftOne o (V *ᵥ ψ)) ≤ (Real.sqrt n + B * S)^2 := by
  have hδ := fraction_pos hg C
  have hB := loss_pos C
  have hD : 0 < spacing g := spacing_ge hg
  refine ⟨fraction g C ^ 2 / 4, gain g * fraction g C, 2 * loss C * spacing g,
    (2 * spacing g)^3, by positivity, mul_pos (gain_pos hg) hδ, by positivity, ?_⟩
  intro n m hn hm hcap p hp h hh ht
  obtain ⟨k,W,D,hW,hfit,hmean,hscale⟩ := detector_exists hg hn hm hcap hp hh ht
  intro b t
  refine ⟨D.startState b p t, D.testObservable b p t h, D.start_alt _ _ _, D.start_unit _ _ _,
    rotateOp_hermitian _ _ D.observable_hermitian, rotateOp_norm _ _ _ D.observable_norm,
    D.start_zero _ _ _ _, D.start_second _ _ _ _, ?_, ?_⟩
  · exact hmean.trans_eq (D.end_mean b p t h).symm
  refine (D.end_second b t hfit hp hW hh.le).trans ?_
  have hs := responseScale_nonneg p n C W
  exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hscale) 2

end CoulombDynamics.Fermion
