module

public import CoulombDynamics.Model.Translation
public import CoulombDynamics.Fermion.Basic

/-!
# One-record implementation of shifts

On disjoint records the intermediate state in a product of two allowed
shifts is legal automatically. This need not hold for overlapping shifts.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Model

open Matrix
open Fermion

variable {n m g : ℕ}

def singleShift (v : Lattice) : Matrix (Record m g) (Record m g) ℂ :=
  Matrix.of fun x y => if x.2 = y.2 ∧ idx x.1 = idx y.1 + v then 1 else 0

@[simp] theorem singleShift_apply (v : Lattice) (x y : Record m g) :
    singleShift v x y = if x.2 = y.2 ∧ idx x.1 = idx y.1 + v then 1 else 0 := rfl

theorem singleShift_star (v : Lattice) :
    (singleShift v : Matrix (Record m g) (Record m g) ℂ)ᴴ = singleShift (-v) := by
  ext x y
  simp only [conjTranspose_apply, singleShift_apply, ← sub_eq_add_neg,
    eq_sub_iff_add_eq, apply_ite (star : ℂ → ℂ), star_zero, star_one]
  simp only [eq_comm (a := y.2) (b := x.2), eq_comm (a := idx y.1) (b := idx x.1 + v)]

theorem Moves.fixed {d : Fin n → Lattice} {x y : Config n m g}
    (h : Moves d x y) {k : Fin n} (h₀ : d k = 0) : x k = y k := by
  exact Prod.ext (idx_injective m ((h k).2.trans (by rw [h₀, add_zero]))) (h k).1

theorem Moves.fixed_kick {i k : Fin n} {v : Lattice} {x y : Config n m g}
    (h : Moves (kick i v) x y) (hk : k ≠ i) : x k = y k :=
  Moves.fixed h (by simp [kick, hk])

theorem shift_kick_update (i : Fin n) (v : Lattice) (x : Config n m g) (b : Record m g) :
    shift (kick i v) x (Function.update x i b) = singleShift v (x i) b := by
  classical
  have h : Moves (kick i v) x (Function.update x i b) ↔
      (x i).2 = b.2 ∧ idx (x i).1 = idx b.1 + v := by
    constructor
    · intro a
      simpa using a i
    · intro a k
      by_cases hk : k = i
      · simpa [hk] using a
      · simp [kick, hk]
  simp only [shift_apply, h, singleShift_apply]

theorem shift_kick_mulVec (i : Fin n) (v : Lattice) (ψ : Config n m g → ℂ) :
    shift (kick i v) *ᵥ ψ = slot i (singleShift v) ψ := by
  classical
  funext x
  let e : Record m g ↪ Config n m g :=
    ⟨Function.update x i, fun a b h => by simpa using congrFun h i⟩
  let F (y : Config n m g) := shift (kick i v) x y * ψ y
  change (∑ y, F y) = ∑ b, singleShift v (x i) b * ψ (Function.update x i b)
  have aux : ∀ b, singleShift v (x i) b * ψ (Function.update x i b) = F (e b) := by
    intro b
    change _ = shift (kick i v) x (Function.update x i b) * ψ (Function.update x i b)
    rw [shift_kick_update]
  simp_rw [aux]
  rw [← Finset.sum_map]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  have h : ¬ Moves (kick i v) x y := by
    intro hm
    apply hy
    refine Finset.mem_map.mpr ⟨y i, Finset.mem_univ _, ?_⟩
    change Function.update x i (y i) = y
    funext k
    by_cases hk : k = i
    · simp [hk]
    · rw [Function.update_of_ne hk]
      exact hm.fixed_kick hk
  simp [F, shift_apply, h]

theorem shift_pair_factor (i j : Fin n) (hij : i ≠ j) (v : Lattice) :
    (shift (kick i v - kick j v) : Op n m g) =
      shift (kick i v) * shift (kick j (-v)) := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  let z := Function.update x i (y i)
  rw [Finset.sum_eq_single z]
  · have both : Moves (kick i v - kick j v) x y ↔
        Moves (kick i v) x z ∧ Moves (kick j (-v)) z y := by
      constructor
      · intro h
        constructor
        · intro k
          by_cases hk : k = i
          · subst k
            simpa [z, kick, hij] using h i
          · simp [z, kick, hk]
        · intro k
          by_cases hk : k = i
          · simp [z, hk, kick, hij]
          · by_cases hj : k = j <;> simpa [z, kick, hk, hj, hij.symm, sub_eq_add_neg] using h k
      · rintro ⟨h₁,h₂⟩ k
        refine ⟨(h₁ k).1.trans (h₂ k).1, ?_⟩
        rw [(h₁ k).2, (h₂ k).2, kick_neg, Pi.neg_apply, Pi.sub_apply]
        abel
    by_cases ha : Moves (kick i v) x z <;> by_cases hb : Moves (kick j (-v)) z y <;>
      simp only [shift_apply, both, ha, hb, and_true, and_false, ite_false, ite_true,
        mul_zero, mul_one]
  · intro w _ hw
    have h : ¬ (Moves (kick i v) x w ∧ Moves (kick j (-v)) w y) := by
      rintro ⟨h₁,h₂⟩
      apply hw
      funext k
      by_cases hk : k = i
      · subst k
        simp [z, h₂.fixed_kick hij]
      · simp [z, hk, h₁.fixed_kick hk]
    rcases not_and_or.mp h with h|h <;> simp only [shift_apply, ite_eq_right h, mul_zero, zero_mul]
  · simp

theorem shift_pair_mulVec (i j : Fin n) (hij : i ≠ j) (v : Lattice)
    (ψ : Config n m g → ℂ) :
    shift (kick i v - kick j v) *ᵥ ψ =
      slot i (singleShift v) (slot j (singleShift (-v)) ψ) := by
  rw [shift_pair_factor i j hij, ← Matrix.mulVec_mulVec, shift_kick_mulVec, shift_kick_mulVec]

end CoulombDynamics.Model
