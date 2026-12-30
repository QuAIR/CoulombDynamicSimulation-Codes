module

public import CoulombDynamics.Partition.JointEntries
public import CoulombDynamics.Partition.SignedEntry

/-!
# Each capped call is a conditional permutation of the data followed by phases

The acceptance predicate for an individual coloring affects only the
data block. The capacity predicate also disables the signs, as required
for an exact identity on every branch over budget.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Layout

open Execution ColorWord ControlWord Matrix Finset
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 480000

variable {n m g N S Q P w : ℕ} {J V σ : Type} (A : Layout N S J V)
  (D : System n m g N w σ V) [Fintype J]

def factor (z : A.Names Q P) (R : ℕ) : ℂ :=
  if A.good z R then ∏ j, sign (z j) else 1

def signs (Q P R : ℕ) : Matrix (A.Joint D Q P) (A.Joint D Q P) ℂ :=
  Matrix.diagonal fun x => A.factor x.2 R

variable [NeZero Q] (hQ : 4 ≤ Q) (R : ℕ) (T : ℝ)

def blocks (P : ℕ) :=
  Matrix.blockDiagonal fun z : A.Names Q P => (A.splitAt z D hQ R).operation D T

include hQ in
theorem batch_call (x y : A.States D) (z u : A.Names Q P) :
    (A.batch D Q P T).call (x,z) (y,u) =
      (∏ j : A.jobs Q, if z j = u j then sign (z j) *
        selected (outcomes D (A.span j.val) Q P T) (z j) (x j.val) (y j.val) else 0) *
      A.others D Q x y := by
  let p := A.entry D Q P T
  change (Item.assemble (amplitude Q) (univ.toList.map p)).call
    (Item.listJoint p (A.tagged D Q P T (x,z)).1)
    (Item.listJoint p (A.tagged D Q P T (y,u)).1) * A.others D Q x y = _
  rw [Item.list_call]
  apply congrArg (· * _)
  refine prod_congr rfl fun j _ => ?_
  exact signed_entry (by omega : 2 ≤ 32 * Q) (by omega : 2 ≤ 64 * Q)
    (outcomes D (A.span j.val) Q P T) (x j.val) (y j.val) (z j) (u j)

theorem selected_eq (z : A.Names Q P) (h : A.good z R) (j : A.jobs Q) :
    selected (outcomes D (A.span j.val) Q P T) (z j) =
      (A.splitAt z D hQ R).part D T j.val := by
  rw [selected_outcomes,Split.part]
  change _ = if A.run z D R j.val then
    colorPath (D.localTable (A.span j.val)) (A.colors z D j.val) T else 1
  have he : A.run z D R j.val ↔ (z j).2 = 0 ∧ genuine (z j) ∧ accepted D (A.span j.val) (z j) := by
    unfold run awake permitted colors accepted
    rw [A.at_job]
    simp only [h,j.property,true_and]
  rw [he]
  unfold colors
  rw [A.at_job]
  split_ifs <;> rfl

theorem selected_product (x y : A.States D) (z : A.Names Q P) (h : A.good z R) :
    (A.batch D Q P T).call (x,z) (y,z) = A.factor z R *
      (A.splitAt z D hQ R).operation D T x y := by
  rw [A.batch_call D hQ T,factor,ite_eq_left h]
  simp only [ite_true,prod_mul_distrib,mul_assoc,A.selected_eq D hQ R T z h]
  rw [Split.operation,Matrix.of_apply]
  refine congrArg (_ * ·) (A.groups_prod D Q x y _ ?_)
  intro j
  rw [Split.part,ite_eq_right (fun hr => j.property hr.2.1.1)]

theorem over_budget (z : A.Names Q P) (h : ¬A.good z R) :
    (A.splitAt z D hQ R).operation D T = 1 := by
  ext x y
  have he (j : J) : (A.splitAt z D hQ R).part D T j = 1 :=
    ite_eq_right (fun hr => h hr.1)
  simp only [Split.operation,Matrix.of_apply,he]
  exact (Independent.identity_entry x y).trans Matrix.one_apply.symm

theorem batch_invoke (P : ℕ) :
    (A.batch D Q P T).invoke R = A.signs D Q P R * A.blocks D hQ R T P := by
  ext ⟨x,z⟩ ⟨y,u⟩
  rw [Batch.invoke,bypass_entry,A.batch_load,signs,Matrix.diagonal_mul,blocks,
    Matrix.blockDiagonal_apply']
  by_cases h : z = u
  · subst u
    rw [ite_eq_left rfl]
    by_cases hg : A.good z R
    · rw [ite_eq_right (not_lt.mpr hg),A.selected_product D hQ R T x y z hg]
    rw [ite_eq_left (lt_of_not_ge hg),A.over_budget D hQ R T z hg,factor,ite_eq_right hg,one_mul]
    simp [Matrix.one_apply]
  rw [ite_eq_right h,mul_zero]
  split
  · simp [h]
  rw [A.batch_call D hQ T]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rw [prod_eq_zero (mem_univ j) (ite_eq_right hj),zero_mul]

end CoulombDynamics.Partition.Window.Layout
