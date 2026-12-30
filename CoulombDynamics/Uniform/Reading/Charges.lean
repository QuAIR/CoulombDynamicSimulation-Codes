module

public import CoulombDynamics.Uniform.Reading.Fields

/-!
# Using the same copies to compare exact and dyadic sources
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Reading

open Model CoulombDynamics.Frame

variable {p : Parameters} {T : ℝ} {b : ℕ}

def coarse (q : Parameters) : CoarseCharges q where
  code a := ⌊q.charge a⌋
  close a := abs_le.mpr ⟨by linarith [Int.floor_le (q.charge a)],
    by linarith [Int.lt_floor_add_one (q.charge a)]⟩

/-- A floor is used only on the dyadic representative. Its unit grid
also covers every compatible physical source. -/
def common (s : Supply p T) (hb : 1 ≤ b) : CoarseCharges p where
  code a := ⌊((capture s b).model b).charge a⌋
  close a := by
    have h := charge_bounds s b a
    let y := ((capture s b).model b).charge a
    exact abs_le.mpr ⟨by linarith [Int.floor_le y,narrow hb],
      by linarith [Int.lt_floor_add_one y]⟩

theorem tables (s : Supply p T) (hb : 1 ≤ b) {δ : ℝ} (hu : unitError b ≤ δ) :
    TableClose (common s hb).exactTable
      (coarse ((capture s b).model b)).exactTable δ := by
  have hd := (unitError_pos b).le.trans hu
  constructor
  · rintro (_ | ⟨i,_⟩)
    · change |(0:ℝ)-0| ≤ _
      simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd
    · let z := (common s hb).copies i
      have h₁ : (1:ℝ) ≤ z := by exact_mod_cast (common s hb).copies_pos i
      change |p.charge i / z - ((capture s b).model b).charge i / z| ≤ _
      rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg z : (0:ℝ) ≤ z)]
      refine (div_le_self (abs_nonneg _) h₁).trans ?_
      obtain ⟨h,h'⟩ := charge_bounds s b i
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  · rintro (_ | ⟨i,_⟩) j
    · change |Int.fract (0:ℝ)-0| ≤ _
      simpa using hd
    · exact (s.coordinate i j b).close.trans hu

end CoulombDynamics.Uniform.Reading
