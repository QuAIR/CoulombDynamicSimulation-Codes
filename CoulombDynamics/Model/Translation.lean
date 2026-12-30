module

public import CoulombDynamics.Model.Lattice

/-!
# Truncated momentum translations

The two-electron transfer moves the two records simultaneously. The extension
to all integer displacements lets us prove the cutoff and reversal laws once.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Model

open Matrix
open scoped ComplexConjugate

variable {n m g : ℕ}

abbrev Op (n m g : ℕ) := Matrix (Config n m g) (Config n m g) ℂ

/-- All spins are carried along and every final momentum must be legal. -/
def Moves (d : Fin n → Lattice) (x y : Config n m g) : Prop :=
  ∀ k, (x k).2 = (y k).2 ∧ idx (x k).1 = idx (y k).1 + d k

/-- The matrix entry from input y to output x. -/
def shift (d : Fin n → Lattice) : Op n m g :=
  open Classical in Matrix.of fun x y => if Moves d x y then 1 else 0

lemma shift_apply (d : Fin n → Lattice) (x y : Config n m g) [Decidable (Moves d x y)] :
    shift d x y = if Moves d x y then 1 else 0 := by
  simp [shift]

theorem moves_reverse (d : Fin n → Lattice) (x y : Config n m g) :
    Moves (-d) y x ↔ Moves d x y := by
  simp only [Moves, Pi.neg_apply, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  simp only [eq_comm]

theorem shift_star (d : Fin n → Lattice) : (shift d : Op n m g)ᴴ = shift (-d) := by
  classical
  ext x y
  simp [conjTranspose_apply, shift_apply, moves_reverse d y x]

theorem moves_unique_output {d : Fin n → Lattice} {x x' y : Config n m g}
    (hx : Moves d x y) (hx' : Moves d x' y) : x = x' := by
  funext k
  apply Prod.ext
  · exact idx_injective m ((hx k).2.trans (hx' k).2.symm)
  · exact (hx k).1.trans (hx' k).1.symm

theorem moves_unique_input {d : Fin n → Lattice} {x y y' : Config n m g}
    (hy : Moves d x y) (hy' : Moves d x y') : y = y' :=
  moves_unique_output ((moves_reverse d _ _).mpr hy) ((moves_reverse d _ _).mpr hy')

theorem shift_zero (n m g : ℕ) : (shift 0 : Op n m g) = 1 := by
  classical
  ext x y
  have h : Moves 0 x y ↔ x = y := by
    refine ⟨fun a => moves_unique_output a (y := y) ?_, ?_⟩
    · simp [Moves]
    · rintro rfl
      simp [Moves]
  rw [shift_apply, Matrix.one_apply]
  by_cases he : x = y
  · rw [ite_eq_left (h.mpr he), ite_eq_left he]
  · rw [ite_eq_right (mt h.mp he), ite_eq_right he]

/-- At a boundary the entire column is zero. There is no modular wraparound. -/
theorem shift_kills_exit (y : Config n m g) (d : Fin n → Lattice) (i : Fin n) (j : Fin 3)
    (h : idx (y i).1 j + d i j < -(m : ℤ) ∨ (m : ℤ) < idx (y i).1 j + d i j)
    (x : Config n m g) : shift d x y = 0 := by
  classical
  rw [shift_apply, ite_eq_right]
  intro hx
  have hi := congrFun (hx i).2 j
  rw [Pi.add_apply] at hi
  have := idx_lower (x i).1 j
  have := idx_upper (x i).1 j
  omega

def kick (i : Fin n) (v : Lattice) : Fin n → Lattice :=
  fun k => if k = i then v else 0

@[simp] theorem kick_neg (i : Fin n) (v : Lattice) :
    kick i (-v) = -kick i v := by
  funext k
  by_cases h : k = i <;> simp [kick, h]

@[simp] theorem kick_eq (i : Fin n) (v : Lattice) : kick i v i = v :=
  ite_eq_left rfl

@[simp] theorem sum_kick (i : Fin n) (v : Lattice) : ∑ k, kick i v k = v := by
  simp [kick]

theorem pair_conserves (x y : Config n m g) (i j : Fin n) (v : Lattice)
    (h : shift (kick i v - kick j v) x y ≠ 0) :
    ∑ k, idx (x k).1 = ∑ k, idx (y k).1 := by
  classical
  have hm : Moves (kick i v - kick j v) x y := by
    by_contra hh
    exact h (by rw [shift_apply, ite_eq_right hh])
  simp_rw [fun k => (hm k).2]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_sub_distrib]

theorem shift_permute (π : Equiv.Perm (Fin n)) (d : Fin n → Lattice)
    (x y : Config n m g) :
    shift d (x ∘ π) (y ∘ π) = shift (d ∘ π.symm) x y := by
  classical
  have h : Moves d (x ∘ π) (y ∘ π) ↔ Moves (d ∘ π.symm) x y := by
    constructor
    · intro a k
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using a (π.symm k)
    · intro a k
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using a (π k)
  simp only [shift_apply, h]

theorem kick_permute (π : Equiv.Perm (Fin n)) (v : Lattice) (i : Fin n) :
    (kick i v) ∘ π.symm = kick (π i) v := by
  funext k
  simp [kick, Equiv.symm_apply_eq]

theorem shift_pair_permute (π : Equiv.Perm (Fin n)) (v : Lattice)
    (i j : Fin n) (x y : Config n m g) :
    shift (kick i v - kick j v) (x ∘ π) (y ∘ π) =
      shift (kick (π i) v - kick (π j) v) x y := by
  rw [shift_permute]
  change shift (kick i v ∘ π.symm - kick j v ∘ π.symm) x y = _
  rw [kick_permute, kick_permute]

end CoulombDynamics.Model
