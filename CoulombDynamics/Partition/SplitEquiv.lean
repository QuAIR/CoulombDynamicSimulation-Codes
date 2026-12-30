module

public import CoulombDynamics.Partition.Split

/-!
# Exact exchange of logical coordinates

A split separates all spectator factors and reorders every active
electron into exactly one child, including groups with no electrons.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open ColorWord Model Execution
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {n m g N w Q P S R W b : ℕ} {J V σ : Type} {ξ T : ℝ}

namespace System

variable [NeZero b] (D : System n m g N w σ V) (p : Span V) (c : Fin p.count → ZMod b)

def descend (i : I D.pack p.e) : I D.pack (p.bucket c (D.activeColor p c i)).e :=
  ⟨i.val,(D.active_bucket _ _ _ i).mpr rfl⟩

def buckets : D.Data p ≃ (∀ j, D.Data (p.bucket c j)) where
  toFun x j := D.project p c j x
  invFun y i := y (D.activeColor p c i) (D.descend p c i)
  left_inv x := rfl
  right_inv y := by
    funext j i
    let k := D.parent p c j i
    have he : D.activeColor p c k = j := D.parent_color p c j i
    have hu : ∀ z, D.activeColor p c k = z →
        ∀ i' : I D.pack (p.bucket c z).e, k.val = i'.val →
        y (D.activeColor p c k) (D.descend p c k) = y z i' := by
      rintro _ rfl i' hi
      exact congrArg (y _) (Subtype.ext hi)
    exact hu j he i rfl

end System

namespace Split

variable [Fintype J] {A : Layout N S J V} (F : Split A Q R) (D : System n m g N w σ V)

abbrev Sent := ∀ j : F.Next, D.Data (F.span j)
abbrev Stayed := ∀ j : F.Held, D.Data (A.span j.val)

def repack : A.States D ≃ F.Sent D × F.Stayed D :=
  (Equiv.piEquivPiSubtypeProd F.run (fun j => D.Data (A.span j))).trans
    (Equiv.prodCongr
      ((Equiv.piCongrRight (fun j : Subtype F.run =>
        D.buckets (A.span j.val) (F.color j.val))).trans
        (Equiv.piCurry (fun (j : Subtype F.run) (t : ZMod (F.fan j.val)) =>
          D.Data ((A.span j.val).bucket (F.color j.val) t))).symm)
      (Equiv.refl _))

theorem repack_apply (x : A.States D) :
    F.repack D x = (F.restrict D x, F.hold D x) := rfl

def part (T : ℝ) (j : J) : Matrix (D.Data (A.span j)) (D.Data (A.span j)) ℂ :=
  if F.run j then colorPath (D.localTable (A.span j)) (F.color j) T else 1

def operation (T : ℝ) : Matrix (A.States D) (A.States D) ℂ :=
  Matrix.of fun x y => ∏ j, F.part D T j (x j) (y j)

theorem sent_entries (T : ℝ) (x y : A.States D) :
    (∏ j : Subtype F.run, F.part D T j.val (x j.val) (y j.val)) =
    ∏ j : F.Next, D.target (F.span j) T (F.restrict D x j) (F.restrict D y j) := by
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  rw [part, ite_eq_left j.property,D.colored_entries,Finset.prod_map_toList]
  rfl

theorem held_entries (T : ℝ) (x y : A.States D) :
    (∏ j : F.Held, F.part D T j.val (x j.val) (y j.val)) =
      if F.hold D x = F.hold D y then 1 else 0 := by
  by_cases h : F.hold D x = F.hold D y
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun j _ => by
      rw [part,ite_eq_right j.property,Matrix.one_apply]
      exact ite_eq_left (congrFun h j)
  rw [ite_eq_right h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [part,ite_eq_right j.property,Matrix.one_apply]
  exact ite_eq_right hj

variable {D}

theorem operation_eq (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ)
    (h : A.Valid D Q P W ξ T) :
    F.operation D T =
      Subsystem.inflate (F.repack D) ((F.child hQ hξ h).target D T) := by
  ext x y
  rw [operation,Matrix.of_apply,← Fintype.prod_subtype_mul_prod_subtype F.run,
    F.sent_entries, F.held_entries]
  erw [Subsystem.inflate_apply, F.repack_apply, F.repack_apply]
  simp only [mul_ite,mul_one,mul_zero]
  rfl

end Split

end CoulombDynamics.Partition.Window
