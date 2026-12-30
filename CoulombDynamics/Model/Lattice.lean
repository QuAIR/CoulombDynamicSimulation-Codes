module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite momentum and spin records

A stored coordinate belongs to a finite interval. Its physical index is
obtained by subtracting the cutoff. All shifts are taken in the ambient
integer lattice before testing membership in the interval.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Model

abbrev Lattice := Fin 3 → ℤ
abbrev Momentum (m : ℕ) := Fin 3 → Fin (2 * m + 1)
abbrev Record (m g : ℕ) := Momentum m × Fin g
abbrev Config (n m g : ℕ) := Fin n → Record m g

/-- The finite data specifying one instance of the Hamiltonian. -/
structure Parameters where
  side : ℝ
  sources : ℕ
  charge : Fin sources → ℝ
  position : Fin sources → Fin 3 → ℝ
  side_ge : 1 ≤ side
  charge_pos : ∀ a, 0 < charge a

variable {n m g : ℕ}

lemma Parameters.side_pos (p : Parameters) : 0 < p.side :=
  lt_of_lt_of_le zero_lt_one p.side_ge

def Parameters.total (p : Parameters) : ℝ := ∑ a, p.charge a

/-- Bounds on fixed sources. The same constant is used across sizes. -/
def Parameters.Admissible (p : Parameters) (n C : ℕ) : Prop :=
  p.sources ≤ C * n ∧ p.total ≤ (C : ℝ) * n

def modes (m : ℕ) : ℕ := (2 * m + 1) ^ 3

def Parameters.cutoff (p : Parameters) (m : ℕ) : ℝ := m / p.side

@[simp] lemma card_momentum (m : ℕ) : Fintype.card (Momentum m) = modes m := by
  simp [Momentum, modes]

@[simp] lemma card_record (m g : ℕ) :
    Fintype.card (Record m g) = modes m * g := by
  rw [Fintype.card_prod, card_momentum, Fintype.card_fin]

/-- Physical momentum in lattice units. -/
def idx (p : Momentum m) : Lattice := fun k => (p k).val - (m : ℤ)

theorem idx_injective (m : ℕ) : Function.Injective (@idx m) := by
  intro p q h
  funext k
  apply Fin.ext
  have a := congrFun h k
  simp only [idx] at a
  omega

theorem idx_lower (p : Momentum m) (k : Fin 3) : -(m : ℤ) ≤ idx p k := by
  simp only [idx]
  omega

theorem idx_upper (p : Momentum m) (k : Fin 3) : idx p k ≤ (m : ℤ) := by
  simp only [idx]
  have := (p k).isLt
  omega

theorem exists_idx (v : Lattice) :
    (∃ p : Momentum m, idx p = v) ↔ ∀ k, -(m : ℤ) ≤ v k ∧ v k ≤ m := by
  constructor
  · rintro ⟨p, rfl⟩ k
    exact ⟨idx_lower p k, idx_upper p k⟩
  · intro h
    refine ⟨fun k => ⟨(v k + m).toNat, ?_⟩, ?_⟩
    · have := h k
      omega
    · funext k
      have := h k
      simp only [idx]
      omega

/-- Every difference of legal labels occurs in the transfer box. -/
theorem exists_transfer (p q : Momentum m) :
    ∃ r : Momentum (2*m), idx r = idx p - idx q := by
  apply (exists_idx _).mpr
  intro k
  have h₁ := idx_lower p k
  have h₂ := idx_upper p k
  have h₃ := idx_lower q k
  have h₄ := idx_upper q k
  rw [Pi.sub_apply]
  omega

def reverseMode (p : Momentum m) : Momentum m := fun k => (p k).rev

@[simp] lemma reverseMode_involutive (p : Momentum m) :
    reverseMode (reverseMode p) = p := by
  funext k
  exact Fin.rev_rev _

def reverseEquiv (m : ℕ) : Equiv.Perm (Momentum m) :=
  ⟨reverseMode, reverseMode, reverseMode_involutive, reverseMode_involutive⟩

@[simp] theorem idx_reverse (p : Momentum m) :
    idx (reverseMode p) = - idx p := by
  funext k
  simp only [idx, reverseMode, Pi.neg_apply, Fin.val_rev]
  have := (p k).isLt
  omega

def sq (v : Lattice) : ℝ := ∑ k, (v k : ℝ)^2

theorem sq_nonneg (v : Lattice) : 0 ≤ sq v :=
  Finset.sum_nonneg fun _ _ => _root_.sq_nonneg _

@[simp] theorem sq_neg (v : Lattice) : sq (-v) = sq v := by simp [sq]

theorem sq_pos {v : Lattice} (hv : v ≠ 0) : 0 < sq v := by
  obtain ⟨k,hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have ht : (0:ℝ) < (v k : ℝ)^2 := pow_two_pos_of_ne_zero (by exact_mod_cast hk)
  exact lt_of_lt_of_le ht (Finset.single_le_sum
    (f := fun j => (v j : ℝ)^2) (fun _ _ => _root_.sq_nonneg _) (Finset.mem_univ k))

theorem sq_bound (p : Momentum m) : sq (idx p) ≤ 3 * (m : ℝ)^2 := by
  calc
    _ ≤ ∑ _ : Fin 3, (m : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (idx p i : ℝ) ≤ (m : ℝ) := by exact_mod_cast idx_upper p i
      have lo : -(m : ℝ) ≤ (idx p i : ℝ) := by exact_mod_cast idx_lower p i
      nlinarith
    _ = _ := by simp

end CoulombDynamics.Model
