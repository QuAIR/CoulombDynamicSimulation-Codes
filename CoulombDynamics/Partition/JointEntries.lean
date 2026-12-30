module

public import CoulombDynamics.Partition.JointBound
public import CoulombDynamics.Partition.NameEntries

/-!
# Register-level formulas for all four surrounding segments

The spectators supply Kronecker deltas on precisely the small groups.
Every active key contributes one local amplitude or reflection entry.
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

def others (Q : ℕ) (x y : A.States D) : ℂ :=
  (1 : Matrix (A.Rest D Q) (A.Rest D Q) ℂ) (A.separate D Q x).2 (A.separate D Q y).2

theorem groups_prod (Q : ℕ) (x y : A.States D)
    (p : ∀ j, Matrix (D.Data (A.span j)) (D.Data (A.span j)) ℂ)
    (h : ∀ j : A.Leaves Q, p j.val = 1) :
    (∏ j : A.jobs Q, p j.val (x j.val) (y j.val)) * A.others D Q x y =
      ∏ j, p j (x j) (y j) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => (A.span j).internal N Q)]
  apply congrArg (_ * ·)
  simp only [h]
  exact Matrix.one_apply.trans
    (Independent.identity_entry (A := fun j : A.Leaves Q => D.Data (A.span j.val))
      (A.separate D Q x).2 (A.separate D Q y).2).symm

theorem groups_one (Q : ℕ) (x y : A.States D) :
    (∏ j : A.jobs Q, (1 : Matrix (D.Data (A.span j.val)) (D.Data (A.span j.val)) ℂ)
      (x j.val) (y j.val)) * A.others D Q x y =
      (1 : Matrix (A.States D) (A.States D) ℂ) x y := by
  rw [A.groups_prod D Q x y (fun _ => 1) (fun _ => rfl)]
  exact (Independent.identity_entry x y).trans Matrix.one_apply.symm

theorem groups_large (Q : ℕ) (T : ℝ) (x y : A.States D) :
    (∏ j : A.jobs Q, D.target (A.span j.val) T (x j.val) (y j.val)) * A.others D Q x y =
      A.largeTarget D Q T x y := by
  rw [largeTarget,Independent.apply,← A.groups_prod D Q x y _ (fun j => by
    rw [largePart,ite_eq_right j.property])]
  apply congrArg (· * _)
  exact prod_congr rfl fun j _ => by rw [largePart,ite_eq_left j.property]

variable [NeZero Q] (hQ : 4 ≤ Q)

def wave (Q P : ℕ) (hQ : 4 ≤ Q) (upper : Bool) :
    Matrix (A.Joint D Q P) (A.States D) ℂ :=
  Matrix.of fun x y => (∏ j, amp (SignalPlan.inner hQ) upper (x.2 j)) *
    (1 : Matrix (A.States D) (A.States D) ℂ) x.1 y

def roll (Q P : ℕ) (hQ : 4 ≤ Q) (upper minus : Bool) :
    Matrix (A.Joint D Q P) (A.Joint D Q P) ℂ :=
  Matrix.of fun x y => (∏ j, turn (SignalPlan.inner hQ) (SeedWires N Q P)
    upper minus (x.2 j) (y.2 j)) *
    (1 : Matrix (A.States D) (A.States D) ℂ) x.1 y.1

omit [NeZero Q] in
theorem wave_mul (upper : Bool) (M : Matrix (A.States D) (A.States D) ℂ)
    (x y : A.States D) (z : A.Names Q P) :
    (A.wave D Q P hQ upper * M) (x,z) y =
      (∏ j, amp (SignalPlan.inner hQ) upper (z j)) * M x y := by
  rw [Matrix.mul_apply]
  simp [wave,Matrix.one_apply]

theorem batch_input (P : ℕ) (T : ℝ) :
    (A.batch D Q P T).input = A.wave D Q P hQ false := by
  ext ⟨x,z⟩ y
  let p := A.entry D Q P T
  let Y : ∀ j, (p j).data := (A.separate D Q y).1
  change (Item.assemble (amplitude Q) (univ.toList.map p)).input
    (Item.listJoint p (A.tagged D Q P T (x,z)).1)
    (Item.listData p Y) * A.others D Q x y = _
  rw [Item.list_input,wave,Matrix.of_apply]
  have he (j : A.jobs Q) :
      (Item.localBatch (amplitude Q) (p j)).input
        ((A.tagged D Q P T (x,z)).1 j) (Y j) =
        amp (SignalPlan.inner hQ) false (z j) *
          (1 : Matrix (D.Data (A.span j.val)) (D.Data (A.span j.val)) ℂ) (x j.val) (y j.val) :=
    input_entry (SignalPlan.inner hQ) false
      (x j.val) (y j.val) (z j)
  simp only [he,prod_mul_distrib,mul_assoc,A.groups_one]

theorem batch_target (P : ℕ) (T : ℝ) :
    (A.batch D Q P T).target = A.wave D Q P hQ true * A.largeTarget D Q T := by
  ext ⟨x,z⟩ y
  let p := A.entry D Q P T
  let Y : ∀ j, (p j).data := (A.separate D Q y).1
  change (Item.assemble (amplitude Q) (univ.toList.map p)).target
    (Item.listJoint p (A.tagged D Q P T (x,z)).1)
    (Item.listData p Y) * A.others D Q x y = _
  rw [Item.list_target,A.wave_mul]
  have he (j : A.jobs Q) :
      (Item.localBatch (amplitude Q) (p j)).target
        ((A.tagged D Q P T (x,z)).1 j) (Y j) =
        amp (SignalPlan.inner hQ) true (z j) *
          D.target (A.span j.val) T (x j.val) (y j.val) :=
    output_entry (SignalPlan.inner hQ) true (D.target (A.span j.val) T)
      (x j.val) (y j.val) (z j)
  simp only [he,prod_mul_distrib,mul_assoc,A.groups_large]

theorem batch_afterFirst (P : ℕ) (T : ℝ) :
    (A.batch D Q P T).afterFirst = A.roll D Q P hQ true false := by
  ext ⟨x,z⟩ ⟨y,u⟩
  let p := A.entry D Q P T
  change (Item.assemble (amplitude Q) (univ.toList.map p)).afterFirst
    (Item.listJoint p (A.tagged D Q P T (x,z)).1)
    (Item.listJoint p (A.tagged D Q P T (y,u)).1) * A.others D Q x y = _
  rw [Item.list_afterFirst,roll,Matrix.of_apply]
  have he (j : A.jobs Q) :
      (Item.localBatch (amplitude Q) (p j)).afterFirst
        ((A.tagged D Q P T (x,z)).1 j) ((A.tagged D Q P T (y,u)).1 j) =
        turn (SignalPlan.inner hQ) (SeedWires N Q P) true false (z j) (u j) *
          (1 : Matrix (D.Data (A.span j.val)) (D.Data (A.span j.val)) ℂ) (x j.val) (y j.val) :=
    turn_entry (SignalPlan.inner hQ) true false
      (x j.val) (y j.val) (z j) (u j)
  simp only [he,prod_mul_distrib,mul_assoc,A.groups_one]

theorem batch_beforeThird (P : ℕ) (T : ℝ) :
    (A.batch D Q P T).beforeThird = A.roll D Q P hQ false true := by
  ext ⟨x,z⟩ ⟨y,u⟩
  let p := A.entry D Q P T
  change (Item.assemble (amplitude Q) (univ.toList.map p)).beforeThird
    (Item.listJoint p (A.tagged D Q P T (x,z)).1)
    (Item.listJoint p (A.tagged D Q P T (y,u)).1) * A.others D Q x y = _
  rw [Item.list_beforeThird,roll,Matrix.of_apply]
  have he (j : A.jobs Q) :
      (Item.localBatch (amplitude Q) (p j)).beforeThird
        ((A.tagged D Q P T (x,z)).1 j) ((A.tagged D Q P T (y,u)).1 j) =
        turn (SignalPlan.inner hQ) (SeedWires N Q P) false true (z j) (u j) *
          (1 : Matrix (D.Data (A.span j.val)) (D.Data (A.span j.val)) ℂ) (x j.val) (y j.val) :=
    turn_entry (SignalPlan.inner hQ) false true
      (x j.val) (y j.val) (z j) (u j)
  simp only [he,prod_mul_distrib,mul_assoc,A.groups_one]

end CoulombDynamics.Partition.Window.Layout
