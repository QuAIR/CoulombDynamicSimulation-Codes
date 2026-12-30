module

public import CoulombDynamics.Endpoints.Maker
public import CoulombDynamics.Uniform.SourceIndex
public import CoulombDynamics.Uniform.Duration

/-!
# Integer words for durations, branch tests and free phases
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

variable {n m b L q C : ℕ} {p : Parameters} {T x : ℝ}

def lower (s : DyadicSample b x) : Fraction := ⟨max 0 (s.code - 1),2^b⟩

@[simp] theorem lower_value (s : DyadicSample b x) : (lower s).value = s.down := by
  rw [s.down_code]
  simp [lower,Fraction.value,gridValue]

theorem lower_fits (s : DyadicSample b x) (hx : 0 ≤ x) (hu : x ≤ 2^L) :
    (lower s).Fits (L+b) := by
  refine ⟨Nat.two_pow_pos _,grid_magnitude (w:=L) (b:=b) ?_,
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)⟩
  change |gridValue b (max 0 (s.code-1))| ≤ _
  rw [← s.down_code,abs_of_nonneg s.nonneg]
  exact (s.le hx).trans hu

def integer (k : ℕ) := Fraction.literal k

@[simp] theorem integer_value (k : ℕ) : (integer k).value = k := by simp [integer]

theorem integer_fits (k : ℕ) (h : k ≤ 2^b) : (integer k).Fits b :=
  Fraction.fits_literal _ (by simpa using h)

def width (r : ScalarSample p T b) (n : ℕ) : ℕ :=
  n + (∑ i : Fin p.sources, r.coarse.copies i) + 1

theorem width_eq (r : ScalarSample p T b) (n : ℕ) : width r n = r.records n := by
  simp [width,ScalarSample.records,recordCount_eq,ScalarSample.Replica,CoarseCharges.Replica,
    Fintype.card_sigma,add_assoc]

def scale (r : ScalarSample p T b) (n m q : ℕ) : ℕ :=
  scaleCode (width r n) m (bandsNeeded n m) q

theorem scale_eq (r : ScalarSample p T b) (n m q : ℕ) :
    (scale r n m q:ℝ) = r.scale n m q := by
  rw [scale,width_eq,ScalarSample.scale,scale_exact]

def duration (z : Stage) (r : ScalarSample p T b) (n m q : ℕ) : Fraction :=
  match z with
  | .bare => (((integer 416).times (integer (width r n))).times
      ((integer m).times (lower r.inverse))).times (lower r.time)
  | .rotation => integer 1
  | .central => (integer (scale r n m q ^ 2)).times (lower r.time)

theorem duration_value (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta) (n m q : ℕ) :
    (duration z r n m q).value = z.span r h n m q := by
  cases z <;> simp [duration,Stage.span,bareDivisor,width_eq,scale_eq,Parameters.cutoff,
    div_eq_mul_inv,r.box_inverse,ScalarSample.beta]

theorem duration_fits (z : Stage) (r : ScalarSample p T b)
    (ha : p.Admissible n C) (hn : 1 ≤ n) (h : (n:ℝ) ≤ 2^L)
    (hm : (m:ℝ) ≤ 2^L) (ht : 0 ≤ T) (hu : T ≤ 2^L) (q : ℕ) :
    (duration z r n m q).Fits (scheduleBits C L b q) := by
  have hN := records_binary h (r.records_bounds hn ha).2
  have hs := chosenScale_binary hN h hm q
  have hN' : width r n ≤ 2^sizeBits C L := by rw [width_eq]; exact_mod_cast hN
  have hD : scale r n m q ≤ 2^scaleBits C L q := by
    rw [scale,width_eq]
    rw [scale_exact] at hs
    exact_mod_cast hs
  have hb : (lower r.inverse).Fits b := by
    simpa using lower_fits r.inverse (inv_nonneg.mpr p.side_pos.le)
      (by simpa using inverse_side_le p : p.side⁻¹ ≤ 2^(0:ℕ))
  have hT := lower_fits r.time ht hu
  cases z with
  | bare =>
    have hM := (integer_fits (b:=L) m (by exact_mod_cast hm)).times hb
    have h₀ := (integer_fits (b:=9) 416 (by decide)).times (integer_fits _ hN')
    exact ((h₀.times hM).times hT).mono (by unfold scheduleBits scaleBits; omega)
  | rotation => exact integer_fits 1 (one_le_pow₀ (by decide))
  | central =>
    have h₀ : scale r n m q ^ 2 ≤ 2^(2*scaleBits C L q) := by
      rw [mul_comm 2,pow_mul]
      exact Nat.pow_le_pow_left hD 2
    exact ((integer_fits _ h₀).times hT).mono (by unfold scheduleBits; omega)

end CoulombDynamics.FinalTime.Maker
