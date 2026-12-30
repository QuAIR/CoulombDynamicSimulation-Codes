module

public import CoulombDynamics.Frame.Shell

/-!
# Energy windows and the longitudinal interval

We work in doubled relative coordinates, so half-integral pair coordinates
cause no rounding. For a wide window we use the whole transfer cube. In a
narrow window the largest output coordinate is at least half the shell
radius. This gives a single longitudinal interval on each signed axis and
also avoids any secondary subdivision close to the origin.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open CoulombDynamics.Model


/-- The relative output in doubled coordinates. -/
def relativeOut (u ν : Lattice) : Lattice := fun k => u k + 2 * ν k

@[simp] theorem relativeOut_apply (u ν : Lattice) (k : Fin 3) :
    relativeOut u ν k = u k + 2 * ν k := rfl

@[simp] theorem relativeOut_reverse (u ν : Lattice) : relativeOut (relativeOut u ν) (-ν) = u := by
  funext k
  simp

/-- The doubled-coordinate energy difference for a two-electron collision. -/
theorem complete_pair (x y ν : Lattice) :
    Model.sq (relativeOut (x - y) ν) - Model.sq (x - y) =
      2 * ((Model.sq (x + ν) + Model.sq (y - ν)) - (Model.sq x + Model.sq y)) := by
  simp only [Model.sq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [relativeOut_apply, Pi.sub_apply, Pi.add_apply]
  push_cast
  ring

/-- The doubled-coordinate energy difference for a single source. -/
theorem complete_source (x ν : Lattice) :
    Model.sq (relativeOut (x + x) ν) - Model.sq (x + x) =
      4 * (Model.sq (x + ν) - Model.sq x) := by
  simp only [Model.sq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [relativeOut_apply, Pi.add_apply]
  push_cast
  ring

/-- A dyadic transfer shell and a closed kinetic window in integer units. -/
structure Candidate (u : Lattice) (r : ℕ) (B : ℝ) (ν : Lattice) : Prop where
  lower : r ≤ boxRadius ν
  upper : boxRadius ν < 2 * r
  energy : |Model.sq (relativeOut u ν) - Model.sq u| ≤ B

theorem Candidate.reverse {u ν : Lattice} {r : ℕ} {B : ℝ} (h : Candidate u r B ν) :
    Candidate (relativeOut u ν) r B (-ν) := by
  constructor
  · simpa using h.lower
  · simpa using h.upper
  · rw [relativeOut_reverse, abs_sub_comm]
    exact h.energy

theorem sq_le_boxRadius (v : Lattice) : Model.sq v ≤ 3 * (boxRadius v : ℝ)^2 := by
  calc
    _ ≤ ∑ _ : Fin 3, (boxRadius v : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro k _
      have h : ((v k).natAbs : ℝ) ≤ boxRadius v := Nat.cast_le.mpr (natAbs_le_boxRadius v k)
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by simp

theorem relative_triangle (u ν : Lattice) :
    2 * boxRadius ν ≤ boxRadius u + boxRadius (relativeOut u ν) := by
  obtain ⟨k, hk⟩ := boxRadius_attained ν
  have h := natAbs_le_boxRadius u k
  have h' := natAbs_le_boxRadius (relativeOut u ν) k
  rw [relativeOut_apply] at h'
  omega

theorem Candidate.radius_lower {u ν : Lattice} {r : ℕ} {B : ℝ} (h : Candidate u r B ν)
    (hn : B < (r : ℝ)^2) : r ≤ 2 * boxRadius (relativeOut u ν) := by
  by_contra! hn'
  have htri := relative_triangle u ν
  have hlo := h.lower
  have h₁ : 2 * (boxRadius (relativeOut u ν) : ℝ) < r := by exact_mod_cast hn'
  have h₂ : 3 * (r : ℝ) < 2 * boxRadius u := by
    exact_mod_cast (show 3 * r < 2 * boxRadius u by omega)
  have h₃ := sq_lt_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (boxRadius (relativeOut u ν))]) h₁
  have h₄ := sq_lt_sq' (by linarith [Nat.cast_nonneg (α := ℝ) r]) h₂
  nlinarith [(abs_le.mp h.energy).1, sq_boxRadius_le u, sq_le_boxRadius (relativeOut u ν)]

/-- The least coordinate with maximal absolute value. -/
def firstAxis (v : Lattice) : Fin 3 :=
  (Finset.univ.filter (fun k => (v k).natAbs = boxRadius v)).min' (by
    obtain ⟨k, hk⟩ := boxRadius_attained v
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)

theorem firstAxis_spec (v : Lattice) : (v (firstAxis v)).natAbs = boxRadius v := by
  have h : firstAxis v ∈ Finset.univ.filter (fun k => (v k).natAbs = boxRadius v) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp h).2

theorem firstAxis_le (v : Lattice) (k : Fin 3) (h : (v k).natAbs = boxRadius v) :
    firstAxis v ≤ k := Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)

/-- Energy in the two transverse outputs, computed from transverse transfers. -/
def transverseSq (u : Lattice) (a : Fin 3) (v : Fin 2 → ℤ) : ℝ :=
  ∑ k : Fin 2, ((u (a.succAbove k) : ℝ) + 2 * (v k : ℝ))^2

theorem relativeOut_sq (u ν : Lattice) (a : Fin 3) :
    Model.sq (relativeOut u ν) =
      ((relativeOut u ν a).natAbs : ℝ)^2 + transverseSq u a (ν ∘ a.succAbove) := by
  rw [Model.sq, Fin.sum_univ_succAbove _ a, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  simp [transverseSq]

/-- Upper integer endpoint on each half-axis. -/
def upperRoot (u : Lattice) (B : ℝ) (a : Fin 3) (v : Fin 2 → ℤ) :=
  Nat.sqrt ⌊Model.sq u + B - transverseSq u a v⌋₊

theorem Candidate.root_bounds {u ν : Lattice} {r : ℕ} {B : ℝ}
    (h : Candidate u r B ν) (a : Fin 3) :
    (relativeOut u ν a).natAbs ≤ upperRoot u B a (ν ∘ a.succAbove) ∧
    (upperRoot u B a (ν ∘ a.succAbove) : ℝ)^2 ≤ ((relativeOut u ν a).natAbs : ℝ)^2 + 2 * B := by
  obtain ⟨hl, hu⟩ := abs_le.mp h.energy
  rw [relativeOut_sq u ν a] at hu hl
  have hpos : 0 ≤ Model.sq u + B - transverseSq u a (ν ∘ a.succAbove) := by
    nlinarith [_root_.sq_nonneg ((relativeOut u ν a).natAbs : ℝ)]
  constructor
  · rw [upperRoot, Nat.le_sqrt', Nat.le_floor_iff hpos]
    push_cast
    linarith
  · unfold upperRoot
    have hh := Nat.sqrt_le' ⌊Model.sq u + B - transverseSq u a (ν ∘ a.succAbove)⌋₊
    apply le_trans (b := (⌊Model.sq u + B - transverseSq u a (ν ∘ a.succAbove)⌋₊ : ℝ))
      (by exact_mod_cast hh)
    apply (Nat.floor_le hpos).trans
    linarith

/-- Number of longitudinal offsets in a narrow shell. -/
def offsetCount (r : ℕ) (B : ℝ) := ⌊2 * B / r⌋₊ + 1

theorem Candidate.offset_lt {u ν : Lattice} {r : ℕ} {B : ℝ}
    (h : Candidate u r B ν) (hr : 0 < r) (hn : B < (r : ℝ)^2) :
    let a := firstAxis (relativeOut u ν)
    upperRoot u B a (ν ∘ a.succAbove) - (relativeOut u ν a).natAbs < offsetCount r B := by
  let a := firstAxis (relativeOut u ν)
  let x := (relativeOut u ν a).natAbs
  let y := upperRoot u B a (ν ∘ a.succAbove)
  change y - x < offsetCount r B
  have hB := (abs_nonneg _).trans h.energy
  obtain ⟨hle, hs⟩ := h.root_bounds a
  change x ≤ y at hle
  change (y : ℝ)^2 ≤ (x : ℝ)^2 + 2 * B at hs
  have hl : r ≤ x + y := by
    have hx : x = boxRadius (relativeOut u ν) := firstAxis_spec _
    have h' := h.radius_lower hn
    omega
  rw [offsetCount, Nat.lt_succ_iff, Nat.le_floor_iff (by positivity), Nat.cast_sub hle,
    le_div_iff₀ (by positivity : (0 : ℝ) < r)]
  have hxr : (x : ℝ) ≤ y := by exact_mod_cast hle
  have hlr : (r : ℝ) ≤ x + (y : ℝ) := by exact_mod_cast hl
  nlinarith [mul_le_mul_of_nonneg_left hlr (sub_nonneg.mpr hxr)]

end CoulombDynamics.Frame
