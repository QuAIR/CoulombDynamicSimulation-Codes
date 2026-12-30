module

public import CoulombDynamics.Frame.Split
public import CoulombDynamics.Frame.Local

/-!
# Spectators of elementary and filtered collisions

A source carries no dynamical Hilbert space. It is included as a label for
placement and counting. All spectator permutations act only on electronic
basis records.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

variable {n m g : ℕ} {σ : Type*}

/-- Electron sites occupy the left summand. -/
def site (σ : Type*) (i : Fin n) : Label n σ := .inl i

theorem shift_supported (s : Finset (Label n σ)) (d : Fin n → Lattice)
    (h : ∀ i, site σ i ∉ s → d i = 0) :
    Supported (site σ) s (shift d : Op n m g) := by
  classical
  have he {x y : Config n m g} (hm : Moves d x y) (i : Fin n) (hi : site σ i ∉ s) :
      x i = y i := by
    refine Prod.ext (idx_injective m ?_) (hm i).1
    rw [(hm i).2, h i hi, add_zero]
  refine ⟨?_, ?_⟩
  · intro x y hx i hi
    apply he _ i hi
    by_contra hn
    exact hx (by rw [shift_apply, ite_eq_right hn])
  · intro π hπ x y
    have hm : Moves d (pointPermutation π x) (pointPermutation π y) ↔ Moves d x y := by
      constructor <;> intro hm i
      · by_cases hi : site σ i ∈ s
        · simpa [hπ i hi] using hm i
        · have he' := he hm i hi
          simp only [pointPermutation_apply] at he'
          simp [(π i).injective he', h i hi]
      · by_cases hi : site σ i ∈ s
        · simpa [hπ i hi] using hm i
        · simp [he hm i hi, h i hi]
    simp only [shift_apply, hm]

theorem edgeOp_supported (s : Finset (Label n σ)) (d : Lattice → Fin n → Lattice)
    (c : Lattice → ℂ) (h : ∀ v i, site σ i ∉ s → d v i = 0) :
    Supported (site σ) s (edgeOp d c : Op n m g) :=
  Supported.sum (fun v _ => (shift_supported s (d v) (h v)).smul (c v))

variable [DecidableEq σ]

def endpoints (e : Edge n σ) : Finset (Label n σ) := {e.1, e.2}

theorem collision_supported (p : Parameters) (S : Charges σ) (e : Edge n σ) :
    Supported (site σ) (endpoints e) (collision p S e : Op n m g) := by
  rcases e with ⟨i | a, j | b⟩ <;> simp only [collision]
  · split
    · rw [pair_eq_edge]
      apply edgeOp_supported
      intro v k hk
      simp only [endpoints, site, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        not_or] at hk
      simp [kick, hk.1, hk.2]
    · exact Supported.zero
  · apply edgeOp_supported
    intro v k hk
    simp [endpoints, site] at hk
    simp [kick, hk]
  · exact Supported.zero
  · exact Supported.zero

theorem energy_additive (κ : ℝ) (x : Config n m g) :
    energy κ x = ∑ i, κ * Model.sq (idx (x i).1) := by rw [energy, Finset.mul_sum]

omit [DecidableEq σ] in
theorem supported_low {s : Finset (Label n σ)} {X : Op n m g}
    (h : Supported (site σ) s X) (κ D : ℝ) :
    Supported (site σ) s (low (energy κ) D X) :=
  h.low _ (fun _ v => κ * Model.sq (idx v.1)) (energy_additive κ) D

omit [DecidableEq σ] in
theorem supported_invGap {s : Finset (Label n σ)} {X : Op n m g}
    (h : Supported (site σ) s X) (κ D : ℝ) :
    Supported (site σ) s (invGap (energy κ) D X) :=
  h.invGap _ (fun _ v => κ * Model.sq (idx v.1)) (energy_additive κ) D

end CoulombDynamics.Frame
