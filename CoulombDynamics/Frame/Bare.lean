module

public import CoulombDynamics.Frame.Dense
public import CoulombDynamics.Frame.Tail

/-!
# Low-cutoff branch without a change of frame

At most four oriented endpoint assignments occur at a two-label support,
including padded zeros. A common normalization for all such slots gives
a duration linear in the cutoff. No frame error is incurred.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

def bareDivisor (N : ℕ) (Λ : ℝ) := 416 * N * Λ

theorem bareDivisor_pos {N : ℕ} {Λ : ℝ} (hN : 0 < N) (hΛ : 0 < Λ) :
    0 < bareDivisor N Λ := by unfold bareDivisor; positivity

variable {n m g : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (p : Parameters) (S : Charges σ) (κ : ℝ)

def barePiece (s : Finset (Label n σ)) : Op n m g := onSupport (oneCollision p S) s

def bareTerms : GeneratorTable n m g σ :=
  fun s => normalized (kinetic (energy κ)) (barePiece p S s)
    (bareDivisor (recordCount n σ) (p.cutoff m))

theorem oneCollision_law :
    TableLaw (site σ) (oneCollision p S : CollisionTable n m g σ 1)
      (potential p S) (52 * p.cutoff m) false where
  total := sum_oneCollision p S
  locality := rawTable_locality p S 0 0 0
  parity _ := collision_adjoint _ _ _
  bound _ := collision_bare_bound _ _ _

theorem sum_bareTerms (t : ℝ) :
    ∑ s, (bareTerms p S κ s t : Op n m g) =
      normalized (kinetic (energy κ)) (potential p S) (bareDivisor (recordCount n σ) (p.cutoff m)) t := by
  rw [← (oneCollision_law (n := n) (m := m) (g := g) p S).grouped, normalized_sum]
  rfl

theorem bareTerms_dense {q : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ recordCount n σ)
    (hm : 1 ≤ m) {ξ : ℝ} (hξ : 0 < ξ) (T : ℝ) :
    Dense (2 * recordCount n σ) q ξ T (bareTerms p S κ : GeneratorTable n m g σ) := by
  have h := oneCollision_law (n := n) (m := m) (g := g) p S
  have hp : 0 < p.cutoff m := div_pos (Nat.cast_pos.mpr hm) p.side_pos
  have hd := bareDivisor_pos hN hp
  constructor
  · intro s t
    exact normalized_supported (h.support s) _ _ _
  · intro s t
    exact normalized_skew _ (h.support_parity s) _ _
  · intro s
    exact normalized_continuous _ _ _
  · intro s t hn
    have he : barePiece p S s ≠ (0 : Op n m g) :=
      fun he => hn (by rw [bareTerms, he, normalized_zero])
    obtain ⟨h₁,h₂⟩ := h.support_size he
    exact ⟨h₁, by omega⟩
  · intro s hs t _
    by_cases hz : barePiece p S s = (0 : Op n m g)
    · rw [bareTerms, hz, normalized_zero]
      exact EntryBound.zero.mono (density_nonneg _ _ hξ.le)
    have he : s.card = 2 := le_antisymm (h.support_size hz).2 hs
    apply ((h.support_bound (by positivity) s).normalized _ hd.le t).mono
    rw [he]
    have hn : (0 : ℝ) < recordCount n σ := by positivity
    norm_num [density, bareDivisor]
    field_simp
    norm_num

/-- The normalized time-ordered exponential is exactly the desired
interaction-picture factor for the direct branch. -/
theorem bare_evolution (hN : 1 ≤ recordCount n σ) (hm : 1 ≤ m) (T : ℝ) :
    let d := bareDivisor (recordCount n σ) (p.cutoff m)
    let A : Op n m g := kinetic (energy κ)
    evolve A T * ordered (fun t => ∑ s, bareTerms p S κ s t) (d * T) =
      evolve (A + potential p S) T := by
  simp only [sum_bareTerms]
  exact normalized_evolution (kinetic_hermitian _) (potential_adjoint p S)
    (bareDivisor_pos hN (div_pos (Nat.cast_pos.mpr hm) p.side_pos)) _

end CoulombDynamics.Frame
