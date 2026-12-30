module

public import CoulombDynamics.Partition.Reindex
public import CoulombDynamics.Partition.LeafAction
public import CoulombDynamics.Partition.ControlChoice

/-!
# Logical registers for the large groups

The small groups are kept as one arbitrary reference. Every large group
carries a local coloring seed, an interpolation node and an activation tag.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Layout

open Execution ColorWord ControlWord Matrix Finset
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {n m g N S Q P w : ℕ} {J V σ : Type} (A : Layout N S J V) (D : System n m g N w σ V)

abbrev Rest (Q : ℕ) := ∀ j : A.Leaves Q, D.Data (A.span j.val)

abbrev Active (Q : ℕ) := ∀ j : A.jobs Q, D.Data (A.span j.val)

def separate (Q : ℕ) : A.States D ≃ A.Active D Q × A.Rest D Q :=
  Equiv.piEquivPiSubtypeProd (fun j => (A.span j).internal N Q) (fun j => D.Data (A.span j))

def localGroup (Q : ℕ) (j : A.jobs Q) := D.group (A.span j.val)

def entry (Q P : ℕ) [NeZero Q] (T : ℝ) (j : A.jobs Q) :=
  (A.localGroup D Q j).item Q P T

abbrev Component (Q P : ℕ) [NeZero Q] (T : ℝ) :=
  ∀ j : A.jobs Q, (A.entry D Q P T j).signal × Fin 4

def tagged (Q P : ℕ) [NeZero Q] (T : ℝ) : A.Joint D Q P ≃ A.Component D Q P T × A.Rest D Q where
  toFun x := (fun j => (((x.1 j.val, (x.2 j).1.1), (x.2 j).1.2), (x.2 j).2),
    (A.separate D Q x.1).2)
  invFun x := ( (A.separate D Q).symm (fun j => (x.1 j).1.1.1,x.2),
    fun j => (((x.1 j).1.1.2,(x.1 j).1.2),(x.1 j).2))
  left_inv x := Prod.ext ((A.separate D Q).symm_apply_apply x.1) rfl
  right_inv x := by
    let y : A.Active D Q := fun j => (x.1 j).1.1.1
    have he := (A.separate D Q).apply_symm_apply (y,x.2)
    have hs := congrArg Prod.snd he
    refine Prod.ext (funext fun j => ?_) hs
    have hy := congrFun (congrArg Prod.fst he) j
    exact congrArg (fun h => (((h,(x.1 j).1.1.2),(x.1 j).1.2),(x.1 j).2)) hy

variable [Fintype J]

def groups (Q : ℕ) := univ.toList.map (A.localGroup D Q)

def items (Q P : ℕ) [NeZero Q] (T : ℝ) := univ.toList.map (A.entry D Q P T)

def dataChart (Q P : ℕ) [NeZero Q] (T : ℝ) :
    A.States D ≃ Item.Data (A.items D Q P T) × A.Rest D Q :=
  (A.separate D Q).trans ((Item.listData (A.entry D Q P T)).prodCongr (Equiv.refl _))

def jointChart (Q P : ℕ) [NeZero Q] (T : ℝ) :
    A.Joint D Q P ≃ Item.Joint (A.items D Q P T) × A.Rest D Q :=
  (A.tagged D Q P T).trans ((Item.listJoint (A.entry D Q P T)).prodCongr (Equiv.refl _))

theorem group_sizes (Q : ℕ) : ((A.groups D Q).map GroupSpec.width).sum ≤ S := by
  rw [groups,List.map_map,sum_map_toList]
  change (∑ j : A.jobs Q, A.len j.val) ≤ S
  have h := A.cells.size
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => (A.span j).internal N Q)] at h
  exact (Nat.le_add_right _ _).trans h

variable [NeZero Q]

theorem load_eq (T : ℝ) (x : A.States D) (z : A.Names Q P) :
    (Item.assemble (amplitude Q) (A.items D Q P T)).load (A.jointChart D Q P T (x,z)).1 =
      ∑ j, A.bill z j := by
  change (Item.assemble (amplitude Q) (univ.toList.map (A.entry D Q P T))).load
    (Item.listJoint (A.entry D Q P T) (A.tagged D Q P T (x,z)).1) = _
  rw [Item.list_load,
    ← Fintype.sum_subtype_add_sum_subtype (fun j => (A.span j).internal N Q) (A.bill z)]
  have he (j : A.Leaves Q) : A.bill z j.val = 0 := by
    rw [bill,ite_eq_right (fun h => j.property h.1)]
  rw [sum_eq_zero (fun j _ => he j),add_zero]
  refine sum_congr rfl fun j _ => ?_
  change (if (z j).2 = 0 then ((A.localGroup D Q j).item Q P T).width else 0) = A.bill z j.val
  rw [GroupSpec.item_width,bill,awake,A.at_job,and_iff_right j.property]
  split_ifs <;> rfl

theorem load_le (Q P : ℕ) [NeZero Q] (T : ℝ) (i : Item.Joint (A.items D Q P T)) :
    (Item.assemble (amplitude Q) (A.items D Q P T)).load i ≤ S := by
  let r : A.Rest D Q := fun _ _ => D.blank
  obtain ⟨⟨x,z⟩,h⟩ := (A.jointChart D Q P T).surjective (i,r)
  have hi : (A.jointChart D Q P T (x,z)).1 = i := congrArg Prod.fst h
  rw [← hi,A.load_eq]
  exact A.total_le z

end CoulombDynamics.Partition.Window.Layout
