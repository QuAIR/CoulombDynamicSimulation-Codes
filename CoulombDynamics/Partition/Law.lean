module

public import CoulombDynamics.Partition.Means
public import CoulombDynamics.Partition.Tail

/-!
# Local color laws and operator expansions

A test depending on at most `n` records need not inspect the remaining
colors. A `k`-fold product of terms supported on at most `P` records per
factor gives such a test with `n = k * P`. Terms outside this size bound
have zero operator coefficient.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset
open scoped Matrix.Norms.L2Operator Classical BigOperators

variable {I V Ω H : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype Ω] [NormedAddCommGroup H] [NormedSpace ℝ H] {b P n : ℕ}

/-- A finite sample agrees with uniform independent colors on every allowed test. -/
def LocalLaw [NeZero b] (C : Ω → V → ZMod b) (n : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ n → ∀ f : (V → ZMod b) → ℝ,
    (∀ c c', (∀ v ∈ S, c v = c' v) → f c = f c') →
      (𝔼 w, f (C w)) = 𝔼 c, f c

theorem LocalLaw.iid (V : Type*) [Fintype V] [DecidableEq V] (b n : ℕ) [NeZero b] :
    LocalLaw (fun c : V → ZMod b => c) n :=
  fun _ _ _ _ => rfl

theorem LocalLaw.mono [NeZero b] {C : Ω → V → ZMod b} {n' : ℕ}
    (h : LocalLaw C n) (hn : n' ≤ n) : LocalLaw C n' :=
  fun S hS => h S (hS.trans hn)

def coef (c : V → ZMod b) (e : I → Edge V) : ℝ :=
  ∏ i, (e i).centered c

def fits (P : ℕ) (e : I → Edge V) : Prop := ∀ i, (e i).val.card ≤ P

omit [Fintype V] [DecidableEq V] in
theorem centered_depends (e : Edge V) (c c' : V → ZMod b)
    (h : ∀ v ∈ e.val, c v = c' v) : e.centered c = e.centered c' := by
  have he : e.mono c ↔ e.mono c' := by
    constructor
    · intro hm x hx
      rw [← h x hx, ← h _ e.anchor_mem]
      exact hm x hx
    · intro hm x hx
      rw [h x hx, h _ e.anchor_mem]
      exact hm x hx
  simp [Edge.centered, Edge.scaled, he]

omit [Fintype V] [DecidableEq I] in
theorem sites_bound {e : I → Edge V} (h : fits P e) :
    (sites e univ).card ≤ Fintype.card I * P := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

omit [DecidableEq I] in
theorem LocalLaw.coef_expect [NeZero b] {C : Ω → V → ZMod b} (h : LocalLaw C n)
    (hk : Fintype.card I * P ≤ n) (e : I → Edge V) (he : fits P e) :
    (𝔼 w, coef (C w) e) = moment e univ true b := by
  have htest := h (sites e univ) ((sites_bound he).trans hk) (fun c => coef c e)
    (fun c c' hc => prod_congr rfl fun i _ =>
      centered_depends (e i) c c' (fun v hv => hc v (mem_biUnion.mpr ⟨i, mem_univ _, hv⟩)))
  simpa [coef, moment, factor] using htest

/-- An expansion in scalar color words with arbitrary ordered coefficients. -/
def synthesize (X : (I → Edge V) → H) (c : V → ZMod b) : H :=
  ∑ e, coef c e • X e

theorem LocalLaw.mean_expansion [NeZero b] {C : Ω → V → ZMod b} (h : LocalLaw C n)
    (hk : Fintype.card I * P ≤ n) (X : (I → Edge V) → H)
    (hX : ∀ e, ¬fits P e → X e = 0) :
    mean Ω H (fun w => synthesize X (C w)) = ∑ e, moment e univ true b • X e := by
  unfold synthesize
  rw [mean_sum univ (fun e w => coef (C w) e • X e)]
  refine sum_congr rfl fun e _ => ?_
  rw [mean_smul]
  by_cases he : fits P e
  · rw [h.coef_expect hk e he]
  · simp [hX e he]

/-- The weighted expectation over all words is bounded by their scalar mass. -/
theorem LocalLaw.norm_expansion [NeZero b] {C : Ω → V → ZMod b} (h : LocalLaw C n)
    (hk : Fintype.card I * P ≤ n) (X : (I → Edge V) → H)
    (hX : ∀ e, ¬fits P e → X e = 0)
    {slots : ℕ} {ξ L : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ e, ‖X e‖ ≤ ∏ i, envelope slots ξ (e i)) :
    ‖mean Ω H (fun w => synthesize X (C w))‖ ≤ mass I V slots ξ L b := by
  rw [h.mean_expansion hk X hX]
  refine (norm_sum_le ..).trans (sum_le_sum fun e _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (moment_nonneg e univ true b)]
  exact mul_le_mul (le_mul_of_one_le_right (moment_nonneg ..) (one_le_pow₀ hL))
    (hbound e) (norm_nonneg _) (mul_nonneg (moment_nonneg ..)
      (pow_nonneg (zero_le_one.trans hL) _))

end CoulombDynamics.Partition.ColorWord
