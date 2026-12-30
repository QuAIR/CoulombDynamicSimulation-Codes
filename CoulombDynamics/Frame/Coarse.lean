module

public import CoulombDynamics.Frame.Schedule
public import CoulombDynamics.Model.Precision

/-!
# Splitting with an inexact charge oracle

A single unit-accuracy estimate of each charge suffices to choose its
number of copies. The rule keeps the size linear and never needs to test
whether a real charge is exactly integral. The extra zero record ensures
at least two total records in every nonempty electronic problem.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

/-- The scale-zero answers of the promised scalar oracle. -/
structure CoarseCharges (p : Parameters) where
  code : Fin p.sources → ℤ
  close : ∀ a, |p.charge a - (code a : ℝ)| ≤ 1

namespace CoarseCharges

variable {p : Parameters} (r : CoarseCharges p)

def copies (a : Fin p.sources) := (r.code a).toNat + 1

@[simp] theorem copies_pos (a : Fin p.sources) : 0 < r.copies a := Nat.succ_pos _

theorem copies_ge (a : Fin p.sources) : p.charge a ≤ r.copies a := by
  have h : (r.code a : ℝ) ≤ (r.code a).toNat := by
    exact_mod_cast Int.self_le_toNat (r.code a)
  unfold copies
  push_cast
  linarith [(abs_le.mp (r.close a)).2]

theorem copies_le (a : Fin p.sources) : (r.copies a : ℝ) ≤ p.charge a + 2 := by
  have h : (-1 : ℝ) < (r.code a : ℝ) := by
    linarith [(abs_le.mp (r.close a)).2, p.charge_pos a]
  have h' : (-1 : ℤ) < r.code a := by exact_mod_cast h
  have hz : ((r.code a).toNat : ℝ) = (r.code a : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ r.code a by omega)
  unfold copies
  push_cast
  rw [hz]
  linarith [(abs_le.mp (r.close a)).1]

abbrev Replica := Option (Σ a : Fin p.sources, Fin (r.copies a))

theorem card_le : (Fintype.card r.Replica : ℝ) ≤ p.total + 2 * p.sources + 1 := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  apply add_le_add_left
  apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ => r.copies_le a)).trans_eq
  simp [Parameters.total, Finset.sum_add_distrib, mul_comm]

theorem size_lower {n : ℕ} (hn : 1 ≤ n) : 2 ≤ recordCount n r.Replica := by
  rw [recordCount_eq, Fintype.card_option]
  omega

theorem size_upper {n C : ℕ} (hn : 1 ≤ n) (h : p.Admissible n C) :
    recordCount n r.Replica ≤ (2 + 3 * C) * n := by
  rw [recordCount_eq]
  have h₁ : (p.sources : ℝ) ≤ C * (n : ℝ) := by exact_mod_cast h.1
  have h₂ := h.2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : (n : ℝ) + Fintype.card r.Replica ≤ (2 + 3 * (C : ℝ)) * n := by
    linarith [r.card_le]
  exact_mod_cast hh

/-- Build a table from any downward charge approximations. -/
def table (z : Fin p.sources → ℝ) (y : Fin p.sources → Fin 3 → ℝ)
    (h₀ : ∀ a, 0 ≤ z a) (h₁ : ∀ a, z a ≤ p.charge a) : Charges r.Replica where
  value
    | none => 0
    | some ⟨a,_⟩ => z a / r.copies a
  position
    | none => 0
    | some ⟨a,_⟩ => y a
  nonneg a := by
    rcases a with _ | ⟨i,k⟩
    · exact le_rfl
    · exact div_nonneg (h₀ i) (Nat.cast_nonneg _)
  le_one a := by
    rcases a with _ | ⟨i,k⟩
    · exact zero_le_one
    · exact (div_le_one (Nat.cast_pos.mpr (r.copies_pos i))).mpr ((h₁ i).trans (r.copies_ge i))

def exactTable := r.table p.charge p.position (fun i => (p.charge_pos i).le) (fun _ => le_rfl)

theorem exact_phase (v : Lattice) :
    (∑ a : r.Replica, (r.exactTable.value a : ℂ) * phase v (r.exactTable.position a)) =
      sourceCoeff p v := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp only [exactTable, table, Complex.ofReal_zero, zero_mul, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hn : ((r.copies i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (r.copies_pos i).ne'
  push_cast
  rw [← mul_assoc, mul_div_cancel₀ _ hn]

theorem exact_amplitude (v : Lattice) :
    (∑ a : r.Replica, sourceAmp p (r.exactTable.value a) (r.exactTable.position a) v) =
      -((weight p v : ℂ) * sourceCoeff p v) := by
  simp only [sourceAmp, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum, r.exact_phase]

theorem exact_source {n m g : ℕ} (i : Fin n) :
    (∑ a : r.Replica, (source p i (r.exactTable.value a) (r.exactTable.position a) :
      Op n m g)) = -nuclear p i := by
  simp only [source, edgeOp, sum_cube]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, r.exact_amplitude, neg_smul, Finset.sum_neg_distrib]
  rfl

theorem exact_potential (n m g : ℕ) :
    (potential p r.exactTable : Op n m g) = V p := by
  rw [potential_formula]
  simp only [r.exact_source, Finset.sum_neg_distrib, V, sub_eq_add_neg]

theorem exact_H (n m g : ℕ) :
    (kinetic (energy (physicalPrefactor p)) + potential p r.exactTable : Op n m g) =
      H p := by
  rw [r.exact_potential, H]
  rfl

end CoarseCharges
end CoulombDynamics.Frame
