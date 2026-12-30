module

public import CoulombDynamics.Frame.Lipschitz

/-!
# Errors of the rounded Hamiltonian

The estimates keep both directions of a transfer coupled throughout
rounding. In particular, the new Hamiltonian is exactly self-adjoint.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

variable {n m g : ℕ} {σ : Type*} {p p' : Parameters} {S S' : Charges σ} {δ : ℝ}

structure TableClose (S S' : Charges σ) (δ : ℝ) : Prop where
  charge : ∀ a, |S.value a - S'.value a| ≤ 2 * δ
  position : ∀ a k, |Int.fract (S.position a k) - S'.position a k| ≤ δ

theorem edgeOp_error (d : Lattice → Fin n → Lattice) (c c' : Lattice → ℂ)
    (p : Parameters) (hδ : 0 ≤ δ) (hm : 1 ≤ m)
    (hc : ∀ v ∈ cube (2*m),
      ‖c v - c' v‖ ≤ ((4 + 48 * m) * δ) * weight (unitBox p) v) :
    EntryBound ((edgeOp d c : Op n m g) - edgeOp d c') (2704 * (m : ℝ)^2 * δ) := by
  rw [edgeOp, edgeOp, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  apply EntryBound.mono (a := ∑ v ∈ cube (2*m), ((4 + 48 * m) * δ) * weight (unitBox p) v)
  · apply EntryBound.sum
    intro v hv
    exact ((shift_entryBound (d v)).smul_complex _).mono (by simpa using hc v hv)
  · rw [← Finset.mul_sum]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc
      _ ≤ (52 * m * δ) * (26 * ((2*m : ℕ) : ℝ) / (unitBox p).side) := by
        have hw : 0 ≤ ∑ v ∈ cube (2*m), weight (unitBox p) v :=
          Finset.sum_nonneg fun _ _ => weight_nonneg _ _
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hδ)
          (weight_cube_le _ _) hw (by positivity)
      _ = _ := by simp only [unitBox, div_one]; push_cast; ring

theorem collision_error (he : |p.side⁻¹ - p'.side⁻¹| ≤ 2 * δ)
    (hs : TableClose S S' δ) (hδ : 0 ≤ δ) (hm : 1 ≤ m) (e : Edge n σ) :
    EntryBound ((collision p S e : Op n m g) - collision p' S' e)
      (2704 * (m : ℝ)^2 * δ) := by
  have hz : EntryBound ((0 : Op n m g) - 0) (2704 * (m : ℝ)^2 * δ) := by
    rw [sub_zero]
    exact EntryBound.zero.mono (by positivity)
  rcases e with ⟨i | a, j | b⟩ <;> simp only [collision]
  · split
    · rw [pair_eq_edge, pair_eq_edge]
      apply edgeOp_error _ _ _ p hδ hm
      intro v _
      apply (weight_error he v).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (α := ℝ) m)]) hδ)
        (weight_nonneg _ _)
    · exact hz
  · apply edgeOp_error _ _ _ p hδ hm
    intro v hv
    have h := sourceAmp_error he (S.nonneg b) (S.le_one b) (S'.nonneg b)
      (S'.le_one b) (hs.charge b) (hs.position b) hv
    simpa only [sourceAmp, phase_fract] using h
  · exact hz
  · exact hz

theorem potential_error [Fintype σ] (he : |p.side⁻¹ - p'.side⁻¹| ≤ 2 * δ)
    (hs : TableClose S S' δ) (hδ : 0 ≤ δ) (hm : 1 ≤ m) :
    ‖(potential p S : Op n m g) - potential p' S'‖ ≤
      2704 * (recordCount n σ : ℝ)^2 * (m : ℝ)^2 * δ := by
  rw [potential, potential, ← Finset.sum_sub_distrib]
  apply (EntryBound.sum_const (s := Finset.univ)
    (Z := fun e => (collision p S e : Op n m g) - collision p' S' e)
    (fun e _ => collision_error he hs hδ hm e)).opNorm.trans_eq
  simp only [Finset.card_univ, Edge, Fintype.card_prod, Nat.cast_mul, recordCount]
  ring

theorem kinetic_norm {κ : ℝ} (hκ : 0 ≤ κ) :
    ‖(kinetic (energy κ) : Op n m g)‖ ≤ κ * (n * (3 * (m : ℝ)^2)) := by
  rw [kinetic, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  intro x
  obtain ⟨ha, hb⟩ := energy_bound hκ x
  rw [Complex.norm_real, Real.norm_of_nonneg ha]
  exact hb

theorem kinetic_error {κ κ' : ℝ} (h₀ : κ' ≤ κ) (h₁ : κ - κ' ≤ 2 * δ) :
    ‖(kinetic (energy κ) : Op n m g) - kinetic (energy κ')‖ ≤
       6 * n * (m : ℝ)^2 * δ := by
  have h : (kinetic (energy κ) : Op n m g) - kinetic (energy κ') =
      kinetic (energy (κ - κ')) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [kinetic, energy, sub_mul]
    · simp [kinetic, hij]
  rw [h]
  apply (kinetic_norm (sub_nonneg.mpr h₀)).trans
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (n : ℝ) * (3 * (m : ℝ)^2))).trans_eq
    (by ring)

theorem recordCount_le_sq [Fintype σ] : (n : ℝ) ≤ (recordCount n σ : ℝ)^2 := by
  have hn : (n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) _
  exact hn.trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast (show n ≤ recordCount n σ by rw [recordCount_eq]; omega)) _)

theorem cutoff_bound (p : Parameters) (m : ℕ) : p.cutoff m ≤ (m : ℝ)^2 := by
  apply (div_le_self (Nat.cast_nonneg _) p.side_ge).trans
  exact_mod_cast Nat.le_self_pow (by decide) _

variable [Fintype σ]

theorem system_norm (p : Parameters) (S : Charges σ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hu : κ ≤ 32) :
    ‖(kinetic (energy κ) + potential p S : Op n m g)‖ ≤
      148 * (recordCount n σ : ℝ)^2 * (m : ℝ)^2 := by
  apply (norm_add_le _ _).trans
  apply (add_le_add (kinetic_norm hκ) (potential_bare_bound p S).opNorm).trans
  apply le_trans (b := 32 * ((recordCount n σ : ℝ)^2 * (3 * (m : ℝ)^2)) +
    52 * (recordCount n σ : ℝ)^2 * (m : ℝ)^2)
  · exact add_le_add (mul_le_mul hu
      (mul_le_mul_of_nonneg_right recordCount_le_sq (by positivity)) (by positivity) (by norm_num))
      (mul_le_mul_of_nonneg_left (cutoff_bound p m) (by positivity))
  · exact le_of_eq (by ring)

theorem system_error (he : |p.side⁻¹ - p'.side⁻¹| ≤ 2 * δ)
    (hs : TableClose S S' δ) (hδ : 0 ≤ δ) (hm : 1 ≤ m)
    {κ κ' : ℝ} (h₀ : κ' ≤ κ) (h₁ : κ - κ' ≤ 2 * δ) :
    ‖(kinetic (energy κ) + potential p S : Op n m g) -
      (kinetic (energy κ') + potential p' S')‖ ≤
      2710 * (recordCount n σ : ℝ)^2 * (m : ℝ)^2 * δ := by
  rw [add_sub_add_comm]
  apply (norm_add_le _ _).trans
  apply (add_le_add (kinetic_error h₀ h₁) (potential_error he hs hδ hm)).trans
  have h : (n : ℝ) ≤ (recordCount n σ : ℝ)^2 := recordCount_le_sq
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (m : ℝ)^2 * δ by positivity)]

end CoulombDynamics.Frame
