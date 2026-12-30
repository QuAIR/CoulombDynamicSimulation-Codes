module

public import CoulombDynamics.Partition.LeafTransfer
public import CoulombDynamics.Partition.LeafAction

/-!
# The spectator and active registers of each extracted leaf
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.LeafTransfer

open Execution ColorWord Workspace Workspace.Routing Workspace.Borrow
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {n m g N S Q w k : ℕ} {J V σ M : Type}
  (A : Layout N S J V) (D : System n m g N w σ V)

theorem view (k Q : ℕ) (M : Type) (x : A.States D) (i : Fin S) :
    staged A D k Q M x ∘ localBank i = Sum.elim (A.leafWindow D Q x i) 0 := by
  funext j
  rcases j with ⟨j,a⟩|a <;> rfl

theorem off (k Q : ℕ) (M : Type) (x : A.States D) (i : Fin S)
    (h : ∀ j : A.Leaves Q, A.cells.head j.val ≠ i) :
    staged A D k Q M x ∘ localBank i = 0 := by
  rw [view,Layout.leafWindow,dite_eq_right (not_exists.mpr h)]
  funext j
  cases j <;> rfl

theorem view_leaf (k Q : ℕ) (M : Type) (x : A.States D) (j : A.Leaves Q) :
    staged A D k Q M x ∘ localBank (A.cells.head j.val) =
      D.leafInput (A.span j.val) M (A.fits j.val) j.property (x j.val) := by
  rw [view,A.leaf_head]
  rfl

theorem retained_eq (j : A.Leaves Q) (x y : A.States D)
    (h : ∀ i, i ≠ j.val → x i = y i) : A.retained D Q x = A.retained D Q y := by
  apply congrArg (A.cells.tabulate (0 : Bits (Row w m g)))
  funext i q
  by_cases hi : i = j.val
  · subst i
    rw [ite_eq_right j.property,ite_eq_right j.property]
  rw [h i hi]

theorem window_eq (j : A.Leaves Q) (x y : A.States D)
    (h : ∀ i, i ≠ j.val → x i = y i)
    (i : Fin S) (hi : i ≠ A.cells.head j.val) :
    A.leafWindow D Q x i = A.leafWindow D Q y i := by
  rw [Layout.leafWindow,Layout.leafWindow]
  split
  · rename_i he
    have hn : he.choose.val ≠ j.val := fun e =>
      hi (he.choose_spec.symm.trans (congrArg A.cells.head e))
    rw [h _ hn]
  rfl

theorem spectator (k : ℕ) (M : Type) (j : A.Leaves Q) (x y : A.States D)
    (h : ∀ i, i ≠ j.val → x i = y i) :
    rest (localBank (A.cells.head j.val)) (staged A D k Q M x) =
      rest (localBank (A.cells.head j.val)) (staged A D k Q M y) := by
  rw [rest_eq_iff]
  rintro (a|a|⟨⟨i,q⟩,a⟩|a) ha
  · change A.retained D Q x a.1 a.2 = A.retained D Q y a.1 a.2
    rw [retained_eq A D j x y h]
  · rfl
  · have hi : i ≠ A.cells.head j.val := by
      rintro rfl
      exact ha ⟨.inl (q,a),rfl⟩
    exact congrFun (window_eq A D j x y h i hi) (q,a)
  · rfl

end CoulombDynamics.Partition.Window.LeafTransfer