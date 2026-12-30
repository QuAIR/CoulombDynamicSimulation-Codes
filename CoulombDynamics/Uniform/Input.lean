module

public import CoulombDynamics.Uniform.Prefactor
public import CoulombDynamics.Uniform.Precision
public import CoulombDynamics.Uniform.Physical

/-!
# Finite scalar inputs and the common rounding model
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

/-- Each field is a request for a signed binary integer. Positions are
fractional coordinates as in the periodic-box input convention. -/
structure Supply (p : Parameters) (T : ℝ) where
  box (k : ℕ) : DyadicSample k (min p.side ((2:ℝ)^k))
  time (k : ℕ) : DyadicSample k T
  weight (i : Fin p.sources) (k : ℕ) : DyadicSample k (p.charge i)
  coordinate (i : Fin p.sources) (a : Fin 3) (k : ℕ) :
    DyadicSample k (Int.fract (p.position i a))

variable {n m b L C : ℕ} {p : Parameters} {T : ℝ}

/-- A witness of nonemptiness only. The construction works with every
supply satisfying its per-query error specification. -/
def witness (p : Parameters) (T : ℝ) : Supply p T where
  box _ := .ofFloor _ _
  time _ := .ofFloor _ _
  weight _ _ := .ofFloor _ _
  coordinate _ _ _ := .ofFloor _ _

namespace Supply

variable (s : Supply p T)

def inverse (b : ℕ) : DyadicSample b p.side⁻¹ :=
  inverseSample p.side_ge (s.box (b+3))

def sample (b : ℕ) : ScalarSample p T b where
  coarse := {
    code := fun i => (s.weight i 0).code
    close := fun i => by
      simpa only [gridValue,unitError,pow_zero,div_one] using (s.weight i 0).close }
  inverse := s.inverse b
  prefactor := prefactorSample (s.inverse (b+11))
  time := s.time b
  charge i := s.weight i b
  position i a := s.coordinate i a b

theorem box_code (b : ℕ) : (s.box b).code.natAbs ≤ 2^(b+1+b) := by
  apply sample_code_bound
  rw [abs_of_nonneg (le_min p.side_pos.le (by positivity))]
  exact min_le_right _ _

theorem time_code (ht : 0 ≤ T) (hu : T ≤ 2^L) (b : ℕ) :
    (s.time b).code.natAbs ≤ 2^(L+1+b) :=
  sample_code_bound _ (by rwa [abs_of_nonneg ht])

theorem weight_code (ha : p.Admissible n C) (hn : (n:ℝ) ≤ 2^L)
    (i : Fin p.sources) (b : ℕ) : (s.weight i b).code.natAbs ≤ 2^(C+L+1+b) := by
  apply sample_code_bound
  rw [abs_of_pos (p.charge_pos i)]
  exact charge_bound ha hn i

theorem position_code (i : Fin p.sources) (a : Fin 3) (b : ℕ) :
    (s.coordinate i a b).code.natAbs ≤ 2^(1+b) := by
  have h : |Int.fract (p.position i a)| ≤ (2:ℝ)^0 := by
    rw [abs_of_nonneg (Int.fract_nonneg _),pow_zero]
    exact (Int.fract_lt_one _).le
  exact sample_code_bound _ h

end Supply

end CoulombDynamics.Uniform
