module

public import CoulombDynamics.Partition.Compression

/-!
# Independent rectangular maps on a dependent family

These maps describe a bank of disjoint calls even when every window
encodes a different number of electrons. Their physical widths can be
identical despite the varying logical dimensions.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Independent

open Matrix Execution Finset
open scoped Classical Matrix.Norms.L2Operator

variable {J : Type} [Fintype J] {A B C : J → Type}

def product (p : ∀ j, Matrix (A j) (B j) ℂ) : Matrix (∀ j, A j) (∀ j, B j) ℂ :=
  Matrix.of fun x y => ∏ j, p j (x j) (y j)

theorem apply (p : ∀ j, Matrix (A j) (B j) ℂ) (x : ∀ j, A j) (y : ∀ j, B j) :
    product p x y = ∏ j, p j (x j) (y j) := rfl

theorem star (p : ∀ j, Matrix (A j) (B j) ℂ) :
    (product p)ᴴ = product (fun j => (p j)ᴴ) := by
  ext x y
  simp [product]

variable [DecidableEq J]

theorem mul [∀ j, Fintype (B j)] (p : ∀ j, Matrix (A j) (B j) ℂ)
    (q : ∀ j, Matrix (B j) (C j) ℂ) :
    product p * product q = product (fun j => p j * q j) := by
  ext x y
  simp only [apply,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

variable [∀ j, DecidableEq (A j)]

omit [DecidableEq J] in
theorem identity_entry (x y : ∀ j, A j) :
    (∏ j, (1 : Matrix (A j) (A j) ℂ) (x j) (y j)) =
      if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp
  rw [ite_eq_right h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (mem_univ j) (by rw [Matrix.one_apply,ite_eq_right hj])

omit [DecidableEq J] in
theorem one : product (fun j => (1 : Matrix (A j) (A j) ℂ)) = 1 := by
  ext x y
  rw [apply,identity_entry,Matrix.one_apply]

theorem isometry [∀ j, Fintype (B j)] (p : ∀ j, Matrix (B j) (A j) ℂ)
    (h : ∀ j, (p j)ᴴ * p j = 1) : (product p)ᴴ * product p = 1 := by
  rw [star,mul]
  simp only [h,one]

theorem unitary [∀ j, Fintype (A j)] (p : ∀ j, Matrix (A j) (A j) ℂ)
    (h : ∀ j, p j ∈ Matrix.unitaryGroup _ ℂ) : product p ∈ Matrix.unitaryGroup _ ℂ := by
  refine ⟨isometry _ (fun j => (h j).1),?_⟩
  change product p * (product p)ᴴ = 1
  rw [star,mul]
  have hu (j : J) : p j * (p j)ᴴ = 1 := (h j).2
  simp only [hu,one]

variable (p : ∀ j, Matrix (A j) (A j) ℂ)

theorem singleton (k : J) :
    product (fun j => if j = k then p j else 1) =
      Subsystem.inflate (Equiv.piSplitAt k A) (p k) := by
  ext x y
  rw [apply,Subsystem.inflate_apply]
  split
  · rename_i h
    rw [prod_eq_single k]
    · rw [ite_eq_left rfl]
      rfl
    · intro j _ hj
      rw [ite_eq_right hj,Matrix.one_apply]
      exact ite_eq_left (congrFun h ⟨j,hj⟩)
    · simp
  · rename_i h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (mem_univ j.val) ?_
    rw [ite_eq_right j.property,Matrix.one_apply]
    exact ite_eq_right hj

end CoulombDynamics.Partition.Independent