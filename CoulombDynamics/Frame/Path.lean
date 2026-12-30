module

public import CoulombDynamics.Frame.Annulus

/-!
# Uniform bounds along arbitrary collision paths

An open chain is tested against an arbitrary terminal band. Its estimate
has one unpaired factor v at that end. Appending an edge inserts the next
window and cancels the old factor against the inverse gap. The recurrence
counts both commutator orders and every dyadic band.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


variable {ι : Type*} [Fintype ι]
variable {E : ι → ℝ} {D C a b : ℝ} {J : ℕ} {X Y : Matrix ι ι ℂ}

theorem EntryBound.bracket (hX : EntryBound X a) (hY : EntryBound Y b) :
    EntryBound (Frame.bracket X Y) (2 * a * b) := by
  exact ((hX.mul hY).sub (hY.mul hX)).mono (le_of_eq (by ring))

def LeafEnvelope (E : ι → ℝ) (C : ℝ) (X : Matrix ι ι ℂ) :=
  ∀ w : ℝ, 1 ≤ w → EntryBound (low E w X) (C * w)

def OpenEnvelope (E : ι → ℝ) (D a : ℝ) (X : Matrix ι ι ℂ) :=
  ∀ u : ℝ, 1 ≤ u → EntryBound (pass E (2 * radius D u) X) (a * u)

def pathRatio (D C : ℝ) (J : ℕ) := 4 * J * C / D

theorem pathRatio_nonneg (hD : 0 ≤ D) (hC : 0 ≤ C) (J : ℕ) :
    0 ≤ pathRatio D C J := by unfold pathRatio; positivity

theorem OpenEnvelope.nonneg (h : OpenEnvelope E D a X) : 0 ≤ a := by
  simpa using (h 1 le_rfl).nonneg

theorem LeafEnvelope.start (hD : 1 ≤ D) (h : LeafEnvelope E C X) :
    OpenEnvelope E D (2 * C * D) X := by
  intro u hu
  have h' : EntryBound (pass E ((2 * D * u)^2) X) (C * (2 * D * u)) := by
    apply h
    have hdu := one_le_mul_of_one_le_of_one_le hD hu
    linarith
  apply (pass_mono (r := 2 * radius D u) h' ?_).mono (le_of_eq (by ring))
  unfold radius
  nlinarith [sq_nonneg (D * u)]

theorem OpenEnvelope.band (h : OpenEnvelope E D a X) (hD : 1 ≤ D)
    {u : ℝ} (hu : 1 ≤ u) :
    EntryBound (bandInv E (radius D u) X) ((radius D u)⁻¹ * (a * u)) := by
  apply bandInv_bound (h _ hu)
  unfold radius
  positivity

theorem OpenEnvelope.append_band (h : OpenEnvelope E D a X) (hD : 1 ≤ D)
    (hY : LeafEnvelope E C Y) {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    EntryBound (pass E (2 * radius D v) (bracket (bandInv E (radius D u) X) Y))
      (4 * C / D * a * v) := by
  rw [insert_window E D X Y hu hv]
  apply (((h.band hD hu).bracket (hY _ (window_ge_one hD hu hv))).pass _ _).mono
  apply le_of_eq
  have hd := zero_lt_one.trans_le hD
  have hu' := zero_lt_one.trans_le hu
  unfold radius window
  field_simp
  ring

theorem OpenEnvelope.step (h : OpenEnvelope E D a X) (hD : 1 ≤ D)
    (hc : Covers E D J) (hY : LeafEnvelope E C Y) :
    OpenEnvelope E D (pathRatio D C J * a) (bracket (invGap E D X) Y) := by
  intro v hv
  rw [inverse_bands hc, bracket_sum_left, pass_sum]
  apply (EntryBound.sum_const (a := 4 * C / D * a * v)
    (s := Finset.range J) (Z := fun j => pass E (2 * radius D v)
      (bracket (bandInv E (radius D (bandScale j)) X) Y))
    (fun j _ => h.append_band hD hY (bandScale_ge j) hv)).mono
  rw [Finset.card_range, pathRatio]
  exact le_of_eq (by ring)

theorem OpenEnvelope.retained (h : OpenEnvelope E D a X) :
    EntryBound (low E D X) a := by
  have h' := h 1 le_rfl
  rw [mul_one] at h'
  apply pass_mono h'
  unfold radius
  nlinarith [sq_nonneg D]

theorem OpenEnvelope.inverse (h : OpenEnvelope E D a X) (hD : 1 ≤ D)
    (hc : Covers E D J) :
    EntryBound (invGap E D X) (J * (a / D^2)) := by
  rw [inverse_bands hc]
  apply (EntryBound.sum_const (a := a / D^2)
    (s := Finset.range J) (Z := fun j => bandInv E (radius D (bandScale j)) X) ?_).mono
  · rw [Finset.card_range]
  intro j _
  have hu := bandScale_ge j
  apply (h.band hD hu).mono
  have hd := zero_lt_one.trans_le hD
  have hu' := zero_lt_one.trans_le hu
  have ha := h.nonneg
  unfold radius
  field_simp
  nlinarith

/-- Inverse chains have one inverse at every collision, including the end. -/
theorem OpenEnvelope.inverse_path {k : ℕ}
    (h : OpenEnvelope E D ((pathRatio D C J)^k * (2 * C * D)) X)
    (hD : 1 ≤ D) (hC : 0 ≤ C) (hc : Covers E D J) :
    EntryBound (invGap E D X) ((pathRatio D C J)^(k + 1)) := by
  apply (h.inverse hD hc).mono
  rw [pow_succ]
  have hd := zero_lt_one.trans_le hD
  have hp := pathRatio_nonneg hd.le hC J
  calc
    _ = (pathRatio D C J)^k * (2 * J * C / D) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hC]) hd.le) (pow_nonneg hp _)

/-- The lone low-pass chain lacks the terminal inverse. -/
theorem OpenEnvelope.low_path {k : ℕ}
    (h : OpenEnvelope E D ((pathRatio D C J)^k * (2 * C * D)) X)
    (hD : 1 ≤ D) (hC : 0 ≤ C) (hJ : 1 ≤ J) :
    EntryBound (low E D X) (D^2 * (pathRatio D C J)^(k + 1)) := by
  apply h.retained.mono
  have hd := zero_lt_one.trans_le hD
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hp := pathRatio_nonneg hd.le hC J
  rw [pow_succ _ k, mul_left_comm (D^2)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
  rw [pathRatio]
  have hc : 2 * C ≤ 4 * J * C := by nlinarith
  field_simp
  nlinarith

end CoulombDynamics.Frame
