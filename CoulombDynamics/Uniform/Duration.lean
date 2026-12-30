module

public import CoulombDynamics.Uniform.Physical

/-!
# Bit lengths of the schedules and the shared threshold
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

variable {n m b L q C : ℕ} {p : Parameters} {T : ℝ}

def scaleCode (N m J q : ℕ) : ℕ :=
  16384 * N * ((q+1)*((2*q+1)^2 * (8*J*(576*shellCount (2*m)))))

theorem scale_exact (N m J q : ℕ) : chosenScale N m J q = (scaleCode N m J q : ℝ) := by
  simp only [scaleCode,chosenScale,errorBase,degreeBase,labelWidth,bareScale]
  push_cast
  rfl

def scaleBits (C L q : ℕ) := 64+sizeBits C L+4*L+3*q

theorem height_scale (r : ScalarSample p T b) (ha : p.Admissible n C) (hn : 1 ≤ n)
    (h : (n:ℝ) ≤ 2^L) (hm : (m:ℝ) ≤ 2^L) (q : ℕ) :
    Height (scaleBits C L q) (r.scale n m q) := by
  have hi := chosenScale_binary (records_binary h (r.records_bounds hn ha).2) h hm q
  rw [ScalarSample.scale,scale_exact]
  rw [scale_exact] at hi
  exact Height.of_nat _ (by exact_mod_cast hi)

theorem height_bare (r : ScalarSample p T b) (ha : p.Admissible n C) (hn : 1 ≤ n)
    (h : (n:ℝ) ≤ 2^L) (hm : (m:ℝ) ≤ 2^L) (ht : 0 ≤ T) (hu : T ≤ 2^L)
    (hr : 0 < r.beta) :
    Height (9+sizeBits C L+(L+b)+(L+b))
      (bareDivisor (r.records n) ((r.box hr).cutoff m) * r.time.down) := by
  have h₉ : Height 9 416 := by simpa using Height.of_nat (w:=9) 416 (by decide)
  exact ((h₉.mul (height_size r ha hn h)).mul (height_cutoff r hr hm)).mul
    (height_time r ht hu)

theorem height_central (r : ScalarSample p T b) (ha : p.Admissible n C) (hn : 1 ≤ n)
    (h : (n:ℝ) ≤ 2^L) (hm : (m:ℝ) ≤ 2^L) (ht : 0 ≤ T) (hu : T ≤ 2^L) (q : ℕ) :
    Height (scaleBits C L q*2+(L+b)) ((r.scale n m q)^2 * r.time.down) :=
  ((height_scale r ha hn h hm q).pow 2).mul (height_time r ht hu)

def scheduleBits (C L b q : ℕ) := 2*scaleBits C L q+2*(L+b)+3

theorem height_duration (r : ScalarSample p T b) (ha : p.Admissible n C) (hn : 1 ≤ n)
    (h : (n:ℝ) ≤ 2^L) (hm : (m:ℝ) ≤ 2^L) (ht : 0 ≤ T) (hu : T ≤ 2^L) (q : ℕ) :
    Height (scheduleBits C L b q) (r.duration n m q) := by
  rw [ScalarSample.duration]
  split
  next hr =>
    rw [duration]
    split
    · exact (height_bare r ha hn h hm ht hu hr).mono (by unfold scheduleBits scaleBits; omega)
    · have h₂ : Height 1 2 := by simpa using Height.of_nat (w:=1) 2 (by decide)
      exact (h₂.add (height_central r ha hn h hm ht hu q)).mono (by unfold scheduleBits; omega)
  next => exact Height.zero _

end CoulombDynamics.Uniform
