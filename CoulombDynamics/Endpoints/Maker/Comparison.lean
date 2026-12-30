module

public import CoulombDynamics.Endpoints.Maker.Duration

/-!
# Finite comparisons and the quadratic phase coefficient
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

variable {n m b L : ℕ} {p : Parameters} {T : ℝ}

def selectMax (u v : Fraction) :=
  if u.num*v.den ≤ v.num*u.den then v else u

theorem selectMax_value {u v : Fraction} (hu : 0 < u.den) (hv : 0 < v.den) :
    (selectMax u v).value = max u.value v.value := by
  have h : u.value ≤ v.value ↔ u.num*v.den ≤ v.num*u.den := by
    rw [Fraction.value,Fraction.value,div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
  rw [selectMax]
  split
  · exact (max_eq_right (h.mpr (by assumption))).symm
  · exact (max_eq_left (le_of_not_ge (mt h.mp (by assumption)))).symm

theorem selectMax_fits {u v : Fraction} (hu : u.Fits L) (hv : v.Fits L) :
    (selectMax u v).Fits L := by unfold selectMax; split <;> assumption

def kineticWord (r : ScalarSample p T b) :=
  let u := lower r.inverse
  selectMax ((integer 4).times (u.times u)) (lower r.prefactor)

theorem kinetic_value (r : ScalarSample p T b) : (kineticWord r).value = r.kappa := by
  unfold kineticWord
  rw [selectMax_value]
  · simp [ScalarSample.kappa,ScalarSample.beta,pow_two]
  · simp [integer,Fraction.literal,Fraction.times,lower]
  · exact Nat.two_pow_pos _

theorem kinetic_fits (r : ScalarSample p T b) : (kineticWord r).Fits (5+2*b) := by
  have hb : (lower r.inverse).Fits b := by
    simpa using lower_fits r.inverse (inv_nonneg.mpr p.side_pos.le)
      (by simpa using inverse_side_le p : p.side⁻¹ ≤ 2^(0:ℕ))
  have hp := lower_fits (L:=5) r.prefactor (prefactor_nonnegative p)
    ((prefactor_le _).trans (by norm_num))
  exact selectMax_fits (((integer_fits (b:=2) 4 (by decide)).times
    (hb.times hb)).mono (by omega)) (hp.mono (by omega))

def phase (r : ScalarSample p T b) :=
  (lower r.time).negative.times (kineticWord r)

theorem phase_value (r : ScalarSample p T b) :
    (phase r).value = -r.time.down*r.kappa := by simp [phase,kinetic_value]

theorem phase_fits (r : ScalarSample p T b) (ht : 0 ≤ T) (hu : T ≤ 2^b) :
    (phase r).Fits (4*b+5) :=
  ((lower_fits r.time ht hu).negative.times (kinetic_fits r)).mono (by omega)

theorem positive_beta (r : ScalarSample p T b) :
    0 < (lower r.inverse).num ↔ 0 < r.beta := by
  rw [ScalarSample.beta,← lower_value,Fraction.value]
  have h : 0 < ((lower r.inverse).den:ℝ) := by simp [lower]
  rw [lt_div_iff₀ h,zero_mul]
  norm_cast

theorem small_cutoff (r : ScalarSample p T b) (h : 0 < r.beta) (m n : ℕ) :
    (m:ℤ)*(lower r.inverse).num ≤ (n:ℤ)*(lower r.inverse).den ↔ (r.box h).cutoff m ≤ n := by
  rw [Parameters.cutoff,div_eq_mul_inv,r.box_inverse,ScalarSample.beta,←lower_value,
    Fraction.value,←mul_div_assoc,div_le_iff₀]
  · norm_cast
  · change (0:ℝ) < ((2^b:ℕ):ℝ)
    positivity

end CoulombDynamics.FinalTime.Maker
