module

public import CoulombDynamics.Partition.NameEntries
public import CoulombDynamics.Partition.ControlChoice
public import CoulombDynamics.Partition.SplitEquiv

/-!
# A single signed selection in coordinates
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ControlWord

open Execution Matrix ColorWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {S α : Type} {K B A : ℕ} [DecidableEq α]

def selected (W : Fin K → Bits S → Matrix α α ℂ) (a : Name S K) : Matrix α α ℂ :=
  if a.2 = 0 then Sum.elim (fun j => W j a.1.1) (fun _ => 1) a.1.2 else 1

theorem signed_entry [Fintype S] (hb : 2 ≤ B) (ha : 2 ≤ A)
    (W : Fin K → Bits S → Matrix α α ℂ) (x y : α) (a b : Name S K) :
    Partition.controlled (doubleSelect (SignalPlan.weights B A K) W) (pair x a) (pair y b) =
      if a = b then sign a * selected W a x y else 0 := by
  rcases a with ⟨⟨s,j⟩,t⟩
  rcases b with ⟨⟨u,i⟩,r⟩
  rw [pair,pair,Partition.controlled,blockDiagonal_apply',selected,sign]
  by_cases ht : t = 0
  · simp only [ht,ite_true, doubleSelect, selector]
    by_cases hr : 0 = r
    · have heq : signedCall (SignalPlan.weights B A K) (fun i => blockDiagonal (W i)) j =
          ((-1 : ℂ) ^ (Wall.order K j).val) •
            (Sum.elim (fun i => blockDiagonal (W i)) (fun _ => 1) j) :=
        Wall.phase_sign hb ha (fun i => blockDiagonal (W i)) j
      rw [ite_eq_left hr,blockDiagonal_apply',heq]
      subst r
      by_cases he : j = i
      · subst i
        cases j <;> simp [blockDiagonal_apply,Matrix.one_apply,mul_ite]
        split_ifs <;> simp_all
      simp [he]
    simp [hr]
  simp [ht,Matrix.one_apply]
  split_ifs <;> simp_all

variable {n m g N Q P w : ℕ} {σ V : Type} [NeZero Q]
  (D : Window.System n m g N w σ V) (p : Window.Span V)

def outcomes (Q P : ℕ) [NeZero Q] (T : ℝ) :=
  (commonField N Q).branchBits Q P ((D.group p).key Q) (p.nominal N) T (D.localTable p)

def accepted (a : InternalName N Q P) :=
  ¬Load.rejected Q (p.nominal N / fan a) (colors (p.e.trans D.index) a)

theorem selected_outcomes (T : ℝ) (a : InternalName N Q P) :
    selected (outcomes D p Q P T) a =
      if a.2 = 0 ∧ genuine a ∧ accepted D p a
      then colorPath (D.localTable p) (colors (p.e.trans D.index) a) T else 1 := by
  rcases a with ⟨⟨s,i|v⟩,t⟩
  · rw [selected]
    by_cases ht : t = 0
    · subst t
      have h : genuine ((s,.inl i),0) := ⟨i,rfl⟩
      simp only [h,true_and,ite_true,Sum.elim_inl]
      change Load.capped Q (p.nominal N / fan ((s,.inl i),0)) (D.localTable p) T
        (colors (p.e.trans D.index) ((s,.inl i),0)) = _
      rw [Load.capped,accepted]
      split_ifs <;> rfl
    simp [ht]
  simp [selected,genuine]

end CoulombDynamics.Partition.ControlWord
