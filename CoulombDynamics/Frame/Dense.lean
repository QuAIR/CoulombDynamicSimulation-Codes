module

public import CoulombDynamics.Frame.Phase
public import CoulombDynamics.Frame.ScaleChoice

/-!
# Normalized generators indexed by unordered supports

The rotation and central interaction are both defined on the original
records. Physical source records do not act on the data but are retained
in the support index. Empty and oversized supports give zero terms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model Set

variable {n m g : ℕ} {σ : Type*}

abbrev GeneratorTable (n m g : ℕ) (σ : Type*) :=
  Finset (Label n σ) → ℝ → Op n m g

/-- Properties verified below for each physical generator. -/
structure Dense (slots q : ℕ) (ξ T : ℝ) (F : GeneratorTable n m g σ) : Prop where
  supported : ∀ s t, Supported (site σ) s (F s t)
  skew : ∀ s t, (F s t)ᴴ = -F s t
  continuous : ∀ s, Continuous (F s)
  size : ∀ s t, F s t ≠ 0 → 2 ≤ s.card ∧ s.card ≤ q + 1
  bound : ∀ s, 2 ≤ s.card → ∀ t ∈ Icc 0 T, EntryBound (F s t) (density slots s.card ξ)

theorem Dense.norm {slots q : ℕ} {ξ T : ℝ} {F : GeneratorTable n m g σ}
    (h : Dense slots q ξ T F) {s : Finset (Label n σ)} (hs : 2 ≤ s.card) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ‖F s t‖ ≤ ((slots : ℝ)⁻¹)^(s.card-1) * ξ^(s.card-2) :=
  (h.bound s hs t ht).opNorm

theorem Dense.commute [DecidableEq σ] {slots q : ℕ} {ξ T : ℝ} {F : GeneratorTable n m g σ}
    (h : Dense slots q ξ T F) {s r : Finset (Label n σ)} (hsr : Disjoint s r) (t u : ℝ) :
    Commute (F s t) (F r u) := (h.supported s t).commute (h.supported r u) hsr

variable [Fintype σ] [DecidableEq σ] (p : Parameters) (S : Charges σ) (κ D : ℝ) (q : ℕ)

def rotationTerms : GeneratorTable n m g σ :=
  fun s t => ∑ j ∈ Finset.range q, (-(t : ℂ)^j) •
    onSupport (inverseTable p S κ D j) s

def centralPiece (s : Finset (Label n σ)) : Op n m g :=
  ∑ j ∈ Finset.range q, onSupport (centerTable (inverseTable p S κ D) (lowTable p S κ D) j) s

def centralTerms : GeneratorTable n m g σ :=
  fun s => normalized (kinetic (energy κ)) (centralPiece p S κ D q s) (D^2)


variable {κ D q} {J : ℕ}

theorem sum_rotationTerms (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (q : ℕ) (t : ℝ) :
    ∑ s, (rotationTerms p S κ D q s t : Op n m g) =
      -generator (energy κ) D (potential p S) q t := by
  unfold rotationTerms generator
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.smul_sum, (inverseTable_law p S hκ hD hc j).grouped, neg_smul, inverseCoeff]

theorem sum_centralPiece (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J) (q : ℕ) :
    ∑ s, (centralPiece p S κ D q s : Op n m g) =
      central (energy κ) D (potential p S) q := by
  unfold centralPiece
  rw [Finset.sum_comm, central]
  exact Finset.sum_congr rfl fun j _ => (central_table p S hκ hD hc hJ j).grouped

theorem sum_centralTerms (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J) (q : ℕ) (t : ℝ) :
    ∑ s, (centralTerms p S κ D q s t : Op n m g) =
      normalized (kinetic (energy κ)) (central (energy κ) D (potential p S) q) (D^2) t := by
  rw [← sum_centralPiece p S hκ hD hc hJ q, normalized_sum]
  rfl

theorem rotationTerms_dense (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J) (hN : 1 ≤ recordCount n σ)
    {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hscale : 64 * recordCount n σ * degreeBase m J q ≤ D * ξ) :
    Dense (2 * recordCount n σ) q ξ 1 (rotationTerms p S κ D q : GeneratorTable n m g σ) := by
  have h := inverseTable_law p S hκ hD hc
  constructor
  · intro s t
    exact Supported.sum (fun j _ => ((h j).support s).smul _)
  · intro s t
    simp only [rotationTerms, conjTranspose_sum, conjTranspose_smul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [(h j).support_parity s]
    simp
  · intro s
    unfold rotationTerms
    fun_prop
  · intro s t hn
    unfold rotationTerms at hn
    obtain ⟨j, hj, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨h₁,h₂⟩ := (h j).support_size (s := s) (fun hz => he (by rw [hz, smul_zero]))
    have hj' := Finset.mem_range.mp hj
    exact ⟨h₁, by omega⟩
  · intro s hs t ht
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hs
    rw [hv, Nat.add_comm 2 v, ← one_mul (density _ _ _)]
    unfold rotationTerms
    apply support_envelope hN (zero_lt_one.trans_le hD) (degreeBase_pos _ hJ _).le
      hξ hξ' hscale zero_le_one
    · intro j _ hj
      have hz : onSupport (inverseTable p S κ D j) s = (0 : Op n m g) := by
        by_contra hn
        have := ((h j).support_size hn).2
        omega
      rw [hz, smul_zero]
    · intro j hj
      have hz : ‖(-(t : ℂ)^j)‖ ≤ 1 := by
        rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact pow_le_one₀ ht.1 ht.2
      apply ((inverse_support_bound p S hκ hD hc (by omega : j + 1 ≤ 2 * q) s).smul_complex _).mono
      exact mul_le_mul_of_nonneg_right hz
        (pow_nonneg (div_nonneg (degreeBase_pos _ hJ _).le (zero_le_one.trans hD)) _)

theorem centralTerms_dense (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J) (hN : 1 ≤ recordCount n σ)
    {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hscale : 64 * recordCount n σ * degreeBase m J q ≤ D * ξ)
    (T : ℝ) : Dense (2 * recordCount n σ) q ξ T
      (centralTerms p S κ D q : GeneratorTable n m g σ) := by
  have h := central_table p S hκ hD hc hJ
  constructor
  · intro s t
    exact normalized_supported (Supported.sum (fun j _ => (h j).support s)) _ _ _
  · intro s t
    apply normalized_skew
    rw [centralPiece, conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (h j).support_parity s
  · exact fun _ => normalized_continuous _ _ _
  · intro s t hn
    have hh : centralPiece p S κ D q s ≠ (0 : Op n m g) := by
      intro hz
      exact hn (by rw [centralTerms, hz, normalized_zero])
    unfold centralPiece at hh
    obtain ⟨j, hj, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    obtain ⟨h₁,h₂⟩ := (h j).support_size he
    have hj' := Finset.mem_range.mp hj
    exact ⟨h₁, by omega⟩
  · intro s hs t _
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hs
    rw [hv, Nat.add_comm 2 v]
    have hb : EntryBound (centralPiece p S κ D q s : Op n m g)
        (D^2 * density (2 * recordCount n σ) (v + 2) ξ) := by
      unfold centralPiece
      apply support_envelope hN (zero_lt_one.trans_le hD) (degreeBase_pos _ hJ _).le
        hξ hξ' hscale (_root_.sq_nonneg _)
      · intro j _ hj
        by_contra hn
        have := ((h j).support_size hn).2
        omega
      · exact fun j hj => central_support_bound p S hκ hD hc hJ (by omega) s
    apply (hb.normalized _ (_root_.sq_nonneg D) t).mono
    rw [inv_mul_cancel_left₀ (by positivity : D^2 ≠ 0)]

end CoulombDynamics.Frame
