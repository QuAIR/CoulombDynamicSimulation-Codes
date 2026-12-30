module

public import CoulombDynamics.Uniform.Words

/-!
# Physical scalar parameters as bounded rational words
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

variable {n m b L q C : ℕ} {p : Parameters} {T : ℝ}

theorem height_beta (r : ScalarSample p T b) :
    Height b r.beta := by
  have hu : p.side⁻¹ ≤ 2^(0:ℕ) := by simpa using inverse_side_le p
  simpa [ScalarSample.beta] using down_height r.inverse (inv_nonneg.mpr p.side_pos.le) hu

theorem height_cutoff (r : ScalarSample p T b) (hr : 0 < r.beta) (hm : (m:ℝ) ≤ 2^L) :
    Height (L+b) ((r.box hr).cutoff m) := by
  rw [Parameters.cutoff,div_eq_mul_inv,r.box_inverse]
  exact (Height.of_nat m (by exact_mod_cast hm)).mul (height_beta r)

theorem height_kappa (r : ScalarSample p T b) : Height (5+2*b) r.kappa := by
  have h : Height 2 4 := by simpa using Height.of_nat (w:=2) 4 (by decide)
  have h₀ := (height_beta r).pow 2
  have h₁ := down_height (w:=5) r.prefactor (prefactor_nonnegative _)
    ((prefactor_le p).trans (by norm_num))
  exact ((h.mul h₀).mono (by omega)).max (h₁.mono (by omega))

theorem height_time (r : ScalarSample p T b) (ht : 0 ≤ T) (hu : T ≤ 2^L) :
    Height (L+b) r.time.down := down_height _ ht hu

def sizeBits (C L : ℕ) := 2+3*C+L

theorem height_size (r : ScalarSample p T b) (ha : p.Admissible n C) (hn : 1 ≤ n)
    (h : (n:ℝ) ≤ 2^L) : Height (sizeBits C L) (r.records n) :=
  Height.of_nat _ (by exact_mod_cast records_binary h (r.records_bounds hn ha).2)

theorem charge_bound (ha : p.Admissible n C) (h : (n:ℝ) ≤ 2^L) (i : Fin p.sources) :
    p.charge i ≤ 2^(C+L) := by
  have he : p.charge i ≤ p.total := Finset.single_le_sum (f:=p.charge)
    (fun j _ => (p.charge_pos j).le) (Finset.mem_univ i)
  rw [pow_add]
  exact (he.trans ha.2).trans (mul_le_mul (nat_le_binary _) h (by positivity) (by positivity))

theorem height_copies (r : ScalarSample p T b) (ha : p.Admissible n C) (h : (n:ℝ) ≤ 2^L)
    (i : Fin p.sources) : Height (C+L+2) (r.coarse.copies i) := by
  have hi := r.coarse.copies_le i
  have hh : (r.coarse.copies i : ℝ) ≤ 2^(C+L+2) := by
    rw [pow_add]
    have hp : (1:ℝ) ≤ 2^(C+L) := one_le_pow₀ (by norm_num)
    linarith [charge_bound ha h i]
  exact Height.of_nat _ (by exact_mod_cast hh)

theorem height_charge (r : ScalarSample p T b) (ha : p.Admissible n C)
    (h : (n:ℝ) ≤ 2^L) (i : r.Replica) : Height (C+L+b+(C+L+2)) (r.table.value i) := by
  rcases i with _ | ⟨j,k⟩
  · exact Height.zero _
  · exact (down_height (r.charge j) (p.charge_pos _).le (charge_bound ha h j)).div
      (height_copies r ha h j)

theorem height_coordinate (r : ScalarSample p T b) (i : r.Replica) (k : Fin 3) :
    Height (1+b) (r.table.position i k) := by
  rcases i with _ | ⟨j,l⟩
  · exact Height.zero _
  · exact sample_height (w:=0) (r.position j k)
      (by rw [abs_of_nonneg (Int.fract_nonneg _),pow_zero]; exact (Int.fract_lt_one _).le)

end CoulombDynamics.Uniform
