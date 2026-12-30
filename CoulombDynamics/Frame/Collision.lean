module

public import CoulombDynamics.Frame.Kinematics
public import CoulombDynamics.Frame.EntryBound
public import CoulombDynamics.Frame.Gap

/-!
# Filtered and bare collision operators

At a fixed input each transfer reaches at most one output. The energy
window therefore bounds column sums by the padded shell cost. Reversal
and conjugation give the identical row estimate, including the source
phase and the sign of the attractive interaction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model
open scoped ComplexConjugate

variable {ι : Type*}

theorem low_sum {α : Type*} (E : ι → ℝ) (D : ℝ) (s : Finset α) (X : α → Matrix ι ι ℂ) :
    low E D (∑ i ∈ s, X i) = ∑ i ∈ s, low E D (X i) := by
  ext i j
  by_cases h : |E i - E j| ≤ D^2 <;> simp [low_apply, Matrix.sum_apply, h]

theorem low_norm_apply (E : ι → ℝ) (D : ℝ) (X : Matrix ι ι ℂ) (i j : ι) :
    ‖low E D X i j‖ ≤ ‖X i j‖ := by
  rw [low_apply]
  split <;> simp

theorem EntryBound.low [Fintype ι] {X : Matrix ι ι ℂ} {a : ℝ} (h : EntryBound X a)
    (E : ι → ℝ) (D : ℝ) : EntryBound (Frame.low E D X) a :=
  h.attenuate (low_norm_apply E D X)

variable {n m g : ℕ}

def edgeOp (d : Lattice → Fin n → Lattice) (c : Lattice → ℂ) : Op n m g :=
  ∑ v ∈ cube (2 * m), c v • shift (d v)

def sourceAmp (p : Parameters) (c : ℝ) (y : Fin 3 → ℝ) (v : Lattice) : ℂ :=
  -((weight p v : ℂ) * c * phase v y)

def source (p : Parameters) (i : Fin n) (c : ℝ) (y : Fin 3 → ℝ) : Op n m g :=
  edgeOp (kick i) (sourceAmp p c y)

theorem pair_eq_edge (p : Parameters) (i j : Fin n) :
    (pair p i j : Op n m g) =
      edgeOp (fun v => kick i v - kick j v) (fun v => (weight p v : ℂ)) := by
  rw [edgeOp, sum_cube]
  rfl

theorem sourceAmp_neg (p : Parameters) (c : ℝ) (y : Fin 3 → ℝ) (v : Lattice) :
    sourceAmp p c y (-v) = conj (sourceAmp p c y v) := by
  simp [sourceAmp, phase_neg]

theorem sourceAmp_bound (p : Parameters) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (y : Fin 3 → ℝ) (v : Lattice) :
    ‖sourceAmp p c y v‖ ≤ weight p v := by
  have hp : ‖phase v y‖ = 1 := by rw [phase, Complex.norm_exp]; simp
  rw [sourceAmp, norm_neg, norm_mul, hp, mul_one, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (weight_nonneg p v), Real.norm_of_nonneg hc]
  exact mul_le_of_le_one_right (weight_nonneg p v) hc'

theorem source_adjoint (p : Parameters) (i : Fin n) (c : ℝ) (y : Fin 3 → ℝ) :
    (source p i c y : Op n m g)ᴴ = source p i c y := by
  rw [source, edgeOp, sum_cube, conjTranspose_sum]
  have h := sum_reverse (2 * m)
    (fun v => (sourceAmp p c y v) • (shift (kick i v) : Op n m g))
  simpa only [conjTranspose_smul, shift_star, sourceAmp_neg, kick_neg, Complex.star_def] using h

theorem shift_col_le (d : Fin n → Lattice) (y : Config n m g) : ∑ x, ‖shift d x y‖ ≤ 1 := by
  classical
  by_cases h : ∃ x, Moves d x y
  · obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single x]
    · rw [shift_apply, ite_eq_left hx, norm_one]
    · intro x' _ hne
      rw [shift_apply, ite_eq_right (fun h' => hne (moves_unique_output h' hx)), norm_zero]
    · simp
  · simp [shift_apply, not_exists.mp h]

theorem shift_entryBound (d : Fin n → Lattice) :
    EntryBound (shift d : Op n m g) 1 := by
  refine ⟨zero_le_one, ?_, shift_col_le d⟩
  intro x
  have h := shift_col_le (-d) x
  rw [← shift_star] at h
  simpa using h

theorem edgeOp_bound (p : Parameters) (d : Lattice → Fin n → Lattice) (c : Lattice → ℂ)
    (hc : ∀ v, ‖c v‖ ≤ weight p v) :
    EntryBound (edgeOp d c : Op n m g) (52 * p.cutoff m) := by
  rw [edgeOp]
  apply EntryBound.mono (a := ∑ v ∈ cube (2 * m), weight p v)
  · apply EntryBound.sum
    intro v _
    exact ((shift_entryBound (d v)).smul_complex _).mono (by simpa using hc v)
  · apply (weight_cube_le p _).trans_eq
    unfold Parameters.cutoff
    push_cast
    ring

def bareScale (m : ℕ) : ℝ := 576 * shellCount (2 * m)

theorem bareScale_pos (m : ℕ) : 0 < bareScale m :=
  mul_pos (by norm_num) (Nat.cast_pos.mpr (shellCount_pos _))

theorem edgeOp_window (p : Parameters) (d : Lattice → Fin n → Lattice) (c : Lattice → ℂ)
    (hc : ∀ v, ‖c v‖ ≤ weight p v) (hadj : (edgeOp d c : Op n m g)ᴴ = edgeOp d c)
    (E : Config n m g → ℝ) (u : Config n m g → Lattice) {w : ℝ} (hw : 1 ≤ w)
    (htest : ∀ {x y : Config n m g} {v : Lattice}, Moves (d v) x y → |E x - E y| ≤ w^2 →
      |Model.sq (relativeOut (u y) v) - Model.sq (u y)| ≤ (p.side * w)^2) :
    EntryBound (low E w (edgeOp d c)) (bareScale m * w) := by
  classical
  apply EntryBound.hermitian (mul_nonneg (bareScale_pos _).le (zero_le_one.trans hw))
    (by rw [low_adjoint, hadj])
  intro y
  let P := fun v => |Model.sq (relativeOut (u y) v) - Model.sq (u y)| ≤ (p.side * w)^2
  let X := fun v => c v • (shift (d v) : Op n m g)
  have hcol (v : Lattice) : ∑ x, ‖low E w (X v) x y‖ ≤ if P v then weight p v else 0 := by
    by_cases hv : P v
    · rw [ite_eq_left hv]
      apply (((shift_entryBound (d v)).smul_complex (c v)).low E w).col y |>.trans
      simpa using hc v
    · rw [ite_eq_right hv]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro x _
      rw [low_apply]
      split
      next he =>
        have hm : ¬Moves (d v) x y := fun h => hv (htest h he)
        simp [X, shift_apply, hm]
      next => simp
  rw [edgeOp, low_sum]
  simp only [Matrix.sum_apply]
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => norm_sum_le (cube (2*m)) (fun v => low E w (X v) x y))).trans
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (s := cube (2*m)) (fun v _ => hcol v)).trans
  rw [← Finset.sum_filter]
  exact window_mass p hw (u y) _ (fun v hv => (Finset.mem_filter.mp hv).2) _
    (fun v hv => (mem_cube.mp (Finset.mem_filter.mp hv).1).trans_lt (shellCount_covers _))

theorem pair_entryBound (p : Parameters) (i j : Fin n) :
    EntryBound (pair p i j : Op n m g) (52 * p.cutoff m) := by
  rw [pair_eq_edge]
  apply edgeOp_bound
  intro v
  rw [Complex.norm_real, Real.norm_of_nonneg (weight_nonneg p v)]

theorem source_entryBound (p : Parameters) (i : Fin n) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (y : Fin 3 → ℝ) : EntryBound (source p i c y : Op n m g) (52 * p.cutoff m) :=
  edgeOp_bound p _ _ (sourceAmp_bound p hc hc' y)

theorem pair_window_bound (p : Parameters) {κ w : ℝ} (hκ : 4 ≤ κ * p.side^2) (hw : 1 ≤ w)
    {i j : Fin n} (hij : i ≠ j) :
    EntryBound (low (energy κ) w (pair p i j : Op n m g)) (bareScale m * w) := by
  have hh := (pair_hermitian (m := m) (g := g) p i j).eq
  rw [pair_eq_edge] at hh ⊢
  apply edgeOp_window p _ _ _ hh _ (pairRelative i j) hw
  · exact fun h => pair_window p hκ hij h
  · intro v
    rw [Complex.norm_real, Real.norm_of_nonneg (weight_nonneg p v)]

theorem source_window_bound (p : Parameters) {κ w : ℝ} (hκ : 4 ≤ κ * p.side^2) (hw : 1 ≤ w)
    (i : Fin n) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (y : Fin 3 → ℝ) :
    EntryBound (low (energy κ) w (source p i c y : Op n m g)) (bareScale m * w) :=
  edgeOp_window p (kick i) (sourceAmp p c y) (sourceAmp_bound p hc hc' y)
    (source_adjoint p i c y) (energy κ) (sourceRelative i) hw (fun h => source_window p hκ h)

end CoulombDynamics.Frame
