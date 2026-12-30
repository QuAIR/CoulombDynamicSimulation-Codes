module

public import CoulombDynamics.Frame.Bare

/-!
# The two simulation schedules

The normalized interaction is followed by the diagonal free phase.
At high cutoff a coupling rotation and its inverse enclose these two
factors. The cutoff decision can use a downward-rounded inverse side:
the duration bound holds across the transition.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

variable {n m g : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (p : Parameters) (S : Charges σ) (κ D : ℝ) (q : ℕ)

/-- One ordered exponential of the sum of the supported terms. -/
def runTerms (F : GeneratorTable n m g σ) := ordered (fun t => ∑ s, F s t)

def lowSchedule (T : ℝ) : Op n m g :=
  evolve (kinetic (energy κ)) T *
    runTerms (bareTerms p S κ) (bareDivisor (recordCount n σ) (p.cutoff m) * T)

def highSchedule (T : ℝ) : Op n m g :=
  let R : Op n m g := runTerms (rotationTerms p S κ D q) 1
  R * (evolve (kinetic (energy κ)) T *
    runTerms (centralTerms p S κ D q) (D^2 * T)) * Rᴴ

theorem lowSchedule_eq (hN : 1 ≤ recordCount n σ) (hm : 1 ≤ m) (T : ℝ) :
    (lowSchedule p S κ T : Op n m g) = evolve (kinetic (energy κ) + potential p S) T :=
  bare_evolution p S κ hN hm T

variable {κ D q} {J : ℕ}

theorem run_rotation (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (q : ℕ) :
    (runTerms (rotationTerms p S κ D q) : ℝ → Op n m g) =
      rotation (energy κ) D (potential p S) q := by
  simp only [runTerms, sum_rotationTerms p S hκ hD hc, rotation]

theorem run_central (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J) (q : ℕ) (T : ℝ) :
    let A : Op n m g := kinetic (energy κ)
    evolve A T * runTerms (centralTerms p S κ D q) (D^2 * T) =
      evolve (A + central (energy κ) D (potential p S) q) T := by
  simp only [runTerms, sum_centralTerms p S hκ hD hc hJ]
  exact normalized_evolution (kinetic_hermitian _) (central_hermitian _ _ _ _
    (potential_adjoint p S)) (by positivity) T

theorem highSchedule_eq (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J) (q : ℕ) (T : ℝ) :
    let A : Op n m g := kinetic (energy κ)
    let R : Op n m g := rotation (energy κ) D (potential p S) q 1
    highSchedule p S κ D q T =
      R * evolve (A + central (energy κ) D (potential p S) q) T * Rᴴ := by
  dsimp only [highSchedule]
  rw [run_rotation p S hκ hD hc, run_central p S hκ hD hc hJ]

theorem highSchedule_bound (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J)
    (hN : 2 ≤ recordCount n σ) (hq : 1 ≤ q)
    (hr : errorRatio (recordCount n σ) m J q D ≤ 1) {T : ℝ} (ht : 0 ≤ T) :
    ‖evolve (kinetic (energy κ) + (potential p S : Op n m g)) T -
       highSchedule p S κ D q T‖ ≤
      T * (truncationFactor (recordCount n σ) (p.cutoff m) D *
        (errorRatio (recordCount n σ) m J q D)^q) := by
  rw [highSchedule_eq p S hκ hD hc hJ]
  exact frame_propagator_bound p S hκ hD hc hJ hN hq hr ht

/-- Total time, including both frame transformations. -/
def duration (n N m J q : ℕ) (Λ T : ℝ) :=
  if Λ ≤ n then bareDivisor N Λ * T else 2 + (chosenScale N m J q)^2 * T

def overhead (m J q : ℕ) (C : ℝ) :=
  2 + 416 * C + (16384 * C * errorBase m J q)^2

/-- The estimate also covers a cutoff Λ' and time t rounded downwards.
No robust test distinguishing Λ from n is needed. -/
theorem duration_bound {n N m J q : ℕ} {T t Λ Λ' C : ℝ}
    (hN : (N : ℝ) ≤ C * n) (hC : 0 ≤ C)
    (hΛ : 0 ≤ Λ') (hΛ' : Λ' ≤ Λ) (ht : 0 ≤ t) (ht' : t ≤ T) :
    duration n N m J q Λ' t ≤ overhead m J q C * (1 + T * n * min (n : ℝ) Λ) := by
  have hT := ht.trans ht'
  have hL := hΛ.trans hΛ'
  have hO : 2 ≤ overhead m J q C := by
    unfold overhead
    nlinarith [_root_.sq_nonneg (16384 * C * errorBase m J q)]
  have h0 : 0 ≤ overhead m J q C := (by norm_num : (0 : ℝ) ≤ 2).trans hO
  rw [duration, mul_add, mul_one]
  split
  next hh =>
    apply le_add_of_nonneg_of_le h0
    have ho : 416 * C ≤ overhead m J q C := by
      unfold overhead
      nlinarith [_root_.sq_nonneg (16384 * C * errorBase m J q)]
    calc
      _ ≤ 416 * (C * n) * min (n : ℝ) Λ * T := by
        unfold bareDivisor
        gcongr
        exact le_min hh hΛ'
      _ = 416 * C * (T * n * min (n : ℝ) Λ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ho (by positivity)
  next hh =>
    rw [min_eq_left ((le_of_not_ge hh).trans hΛ')]
    apply add_le_add hO
    have hb : 0 ≤ errorBase m J q := by
      have h := bareScale_pos m
      unfold errorBase degreeBase
      positivity
    have ho : (16384 * C * errorBase m J q)^2 ≤ overhead m J q C := by
      unfold overhead
      linarith
    calc
      _ ≤ (16384 * (C * n) * errorBase m J q)^2 * T := by
        unfold chosenScale
        gcongr
      _ = (16384 * C * errorBase m J q)^2 * (T * n * n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ho (by positivity)

end CoulombDynamics.Frame
