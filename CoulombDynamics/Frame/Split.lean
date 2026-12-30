module

public import CoulombDynamics.Frame.Collision

/-!
# Splitting sources and indexing elementary collisions

A source of positive weight Z is represented by ceil Z labeled pieces at
the same position. Their total contribution is exact. Padded labels with
zero charge are also allowed in a rounded table.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

/-- A table of source records after splitting or rounding. -/
structure Charges (σ : Type*) where
  value : σ → ℝ
  position : σ → Fin 3 → ℝ
  nonneg : ∀ a, 0 ≤ value a
  le_one : ∀ a, value a ≤ 1

abbrev Pieces (p : Parameters) := Σ a : Fin p.sources, Fin ⌈p.charge a⌉₊

def splitCharges (p : Parameters) : Charges (Pieces p) where
  value a := p.charge a.1 / ⌈p.charge a.1⌉₊
  position a := p.position a.1
  nonneg _ := div_nonneg (p.charge_pos _).le (Nat.cast_nonneg _)
  le_one _ := (div_le_one (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (p.charge_pos _)))).mpr
    (Nat.le_ceil _)

theorem pieces_card (p : Parameters) :
    (Fintype.card (Pieces p) : ℝ) ≤ p.total + p.sources := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Nat.cast_sum]
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => (Nat.ceil_lt_add_one (p.charge_pos a).le).le)).trans_eq
  simp [Finset.sum_add_distrib, Parameters.total]

theorem pieces_linear (p : Parameters) {n C : ℕ} (h : p.Admissible n C) :
    Fintype.card (Pieces p) ≤ 2 * C * n := by
  have h₁ : (p.sources : ℝ) ≤ C * (n : ℝ) := by exact_mod_cast h.1
  have h₂ := h.2
  have hh : (Fintype.card (Pieces p) : ℝ) ≤ 2 * C * n := by
    linarith [pieces_card p]
  exact_mod_cast hh

theorem splitCharges_sum (p : Parameters) (a : Fin p.sources) :
    (∑ k : Fin ⌈p.charge a⌉₊, (splitCharges p).value ⟨a, k⟩) = p.charge a := by
  have hn : (⌈p.charge a⌉₊ : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (p.charge_pos a))).ne'
  simp only [splitCharges, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hn]

theorem split_phase (p : Parameters) (v : Lattice) :
    (∑ a : Pieces p, ((splitCharges p).value a : ℂ) * phase v ((splitCharges p).position a)) =
      sourceCoeff p v := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ k : Fin ⌈p.charge a⌉₊, ((splitCharges p).value ⟨a, k⟩ : ℂ) * phase v (p.position a)) = _
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, splitCharges_sum]

theorem split_amplitude (p : Parameters) (v : Lattice) :
    (∑ a : Pieces p, sourceAmp p ((splitCharges p).value a) ((splitCharges p).position a) v) =
      -((weight p v : ℂ) * sourceCoeff p v) := by
  simp only [sourceAmp, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum, split_phase]

variable {n m g : ℕ}

theorem source_split (p : Parameters) (i : Fin n) :
    (∑ a : Pieces p, (source p i ((splitCharges p).value a) ((splitCharges p).position a) :
      Op n m g)) = -nuclear p i := by
  simp only [source, edgeOp, sum_cube]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, split_amplitude, neg_smul, Finset.sum_neg_distrib]
  rfl

variable {σ : Type*}

/-- Electron and immutable classical labels share a single finite alphabet. -/
abbrev Label (n : ℕ) (σ : Type*) := Fin n ⊕ σ
abbrev Edge (n : ℕ) (σ : Type*) := Label n σ × Label n σ

/-- Canonical edge orientation. All other ordered pairs are zero padding. -/
def collision (p : Parameters) (S : Charges σ) (e : Edge n σ) : Op n m g :=
  match e with
  | (.inl i, .inl j) => if i < j then pair p i j else 0
  | (.inl i, .inr a) => source p i (S.value a) (S.position a)
  | (.inr _, _) => 0

theorem collision_loop (p : Parameters) (S : Charges σ) (a : Label n σ) :
    (collision p S (a,a) : Op n m g) = 0 := by
  cases a <;> simp [collision]

theorem collision_adjoint (p : Parameters) (S : Charges σ) (e : Edge n σ) :
    (collision p S e : Op n m g)ᴴ = collision p S e := by
  rcases e with ⟨i | a, j | b⟩ <;> simp only [collision]
  · split
    · exact pair_hermitian p i j
    · simp
  · exact source_adjoint p i _ _
  · simp
  · simp

theorem collision_window_bound (p : Parameters) (S : Charges σ) (e : Edge n σ)
    {κ w : ℝ} (hκ : 4 ≤ κ * p.side^2) (hw : 1 ≤ w) :
    EntryBound (low (energy κ) w (collision p S e : Op n m g)) (bareScale m * w) := by
  have hz := (EntryBound.zero (ι := Config n m g)).mono
    (mul_nonneg (bareScale_pos m).le (zero_le_one.trans hw))
  rcases e with ⟨i | a, j | b⟩ <;> simp only [collision]
  · split
    next h => exact pair_window_bound p hκ hw h.ne
    next => exact hz.low _ _
  · exact source_window_bound p hκ hw i (S.nonneg b) (S.le_one b) _
  · exact hz.low _ _
  · exact hz.low _ _

theorem collision_bare_bound (p : Parameters) (S : Charges σ) (e : Edge n σ) :
    EntryBound (collision p S e : Op n m g) (52 * p.cutoff m) := by
  have hz := (EntryBound.zero (ι := Config n m g)).mono (show 0 ≤ 52 * p.cutoff m by
    have hp := p.side_pos
    unfold Parameters.cutoff
    positivity)
  rcases e with ⟨i | a, j | b⟩ <;> simp only [collision]
  · split
    · exact pair_entryBound p i j
    · exact hz
  · exact source_entryBound p i (S.nonneg b) (S.le_one b) _
  · exact hz
  · exact hz

variable [Fintype σ]

/-- The potential represented by a finite source table. -/
def potential (p : Parameters) (S : Charges σ) : Op n m g :=
  ∑ e : Edge n σ, collision p S e

theorem potential_adjoint (p : Parameters) (S : Charges σ) :
    (potential p S : Op n m g)ᴴ = potential p S := by
  simp only [potential, conjTranspose_sum, collision_adjoint]

theorem potential_formula (p : Parameters) (S : Charges σ) :
    (potential p S : Op n m g) =
      electron p + ∑ i : Fin n, ∑ a, source p i (S.value a) (S.position a) := by
  rw [potential, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, collision, Finset.sum_add_distrib, Finset.sum_const_zero,
    add_zero]
  rfl

theorem potential_split (p : Parameters) :
    (potential p (splitCharges p) : Op n m g) = V p := by
  rw [potential_formula]
  simp only [source_split, Finset.sum_neg_distrib, V, sub_eq_add_neg]

end CoulombDynamics.Frame
