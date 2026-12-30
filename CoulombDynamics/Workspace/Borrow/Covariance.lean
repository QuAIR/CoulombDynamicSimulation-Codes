module

public import CoulombDynamics.Workspace.Borrow.Rename

/-!
# Exchange covariance of every retained order

The inverse gap and the low pass are equivariant under permutations.
Bracket, averaging and reassociation preserve the law. The result is
proved before grouping, so subsequent selection of whole supports is
allowed.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Matrix
open CoulombDynamics.Model (Parameters Config Op permOp)
open CoulombDynamics.Frame (Label Assignment Charges CollisionTable GeneratorTable)

variable {n m g k l : ℕ} {σ : Type*}

def Covariant (F : CollisionTable n m g σ k) : Prop :=
  ∀ π : Equiv.Perm (Fin n), ∀ w, permOp π (F w) = F (assignmentPerm k π w)

theorem permOp_real (π : Equiv.Perm (Fin n)) (c : ℝ) (X : Op n m g) :
    permOp π (c • X) = c • permOp π X := by ext; rfl

theorem perm_append (π : Equiv.Perm (Fin n)) (u : Assignment (Label n σ) k)
    (v : Assignment (Label n σ) l) :
    assignmentPerm (k+l) π (Fin.append u v) =
      Fin.append (assignmentPerm k π u) (assignmentPerm l π v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [assignmentPerm_apply, Fin.append_left, Fin.append_left, assignmentPerm_apply]
  rw [assignmentPerm_apply, Fin.append_right, Fin.append_right, assignmentPerm_apply]

namespace Covariant

variable {F : CollisionTable n m g σ k} {G : CollisionTable n m g σ l}

theorem join (hf : Covariant F) (hg : Covariant G) : Covariant (Frame.joinTable F G) := by
  intro π w
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv k l).surjective w
  change permOp π (Frame.joinTable F G (Fin.append u v)) = Frame.joinTable F G
    (assignmentPerm (k+l) π (Fin.append u v))
  rw [perm_append, Frame.joinTable_append, Frame.joinTable_append]
  simp only [Frame.bracket, map_sub, map_mul, hf π, hg π]

theorem cast (hf : Covariant F) (e : k = l) : Covariant (Frame.degreeCast e F) := by
  subst l
  exact hf

theorem average (d : ℕ) {B : ℕ → CollisionTable n m g σ k}
    (h : ∀ i, i ≤ d → Covariant (B i)) : Covariant (Frame.averageTable d B) := by
  intro π w
  rw [Frame.averageTable, Frame.averageTable, permOp_real, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j hj => h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) π w

theorem ad {K : (j : ℕ) → CollisionTable n m g σ (j+1)}
    (hK : ∀ j, Covariant (K j)) (hf : Covariant F) (d : ℕ) :
    Covariant (Frame.adTable K d F) := by
  induction d using Nat.strong_induction_on generalizing k F with
  | ind d ih =>
    cases d with
    | zero =>
      rw [Frame.adTable]
      exact hf.cast _
    | succ d =>
      rw [Frame.adTable]
      apply average
      intro j hj
      rw [dite_eq_left hj]
      exact (ih (d-j) (by omega) ((hK j).join hf)).cast _

theorem center {K Y : (j : ℕ) → CollisionTable n m g σ (j+1)}
    (hK : ∀ j, Covariant (K j)) (hY : ∀ j, Covariant (Y j)) (d : ℕ) :
    Covariant (Frame.centerTable K Y d) := by
  rw [Frame.centerTable]
  apply average
  intro j hj
  rw [dite_eq_left hj]
  exact ((hY j).ad hK _).cast _

theorem grouped [Fintype σ] [DecidableEq σ] (hf : Covariant F) (π : Equiv.Perm (Fin n))
    (s : Finset (Label n σ)) :
    permOp π (Frame.onSupport F s) =
      Frame.onSupport F (s.map (renameLabel π).toEmbedding) := by
  rw [Frame.onSupport, Frame.onSupport, map_sum]
  refine Finset.sum_equiv (assignmentPerm k π) (fun w => ?_) (fun w _ => hf π w)
  rw [Frame.mem_assignments, Frame.mem_assignments, rename_touched,
    (Finset.map_injective _).eq_iff]

end Covariant

variable (p : Parameters) (S : Charges σ) (κ D : ℝ)

theorem one_covariant : Covariant (Frame.oneCollision p S : CollisionTable n m g σ 1) :=
  fun π w => permOp_collision π p S (w 0)

theorem raw_covariant (j : ℕ) :
    Covariant (Frame.rawTable p S κ D j : CollisionTable n m g σ (j+1)) := by
  induction j with
  | zero => exact one_covariant p S
  | succ j ih =>
    rw [Frame.rawTable_succ]
    refine Covariant.join ?_ (one_covariant _ _)
    intro π w
    simp only [Frame.inverseTable, permOp_gap, ih π]

theorem inverse_covariant (j : ℕ) :
    Covariant (Frame.inverseTable p S κ D j : CollisionTable n m g σ (j+1)) := by
  intro π w
  simp only [Frame.inverseTable, permOp_gap, raw_covariant p S κ D j π]

theorem low_covariant (j : ℕ) :
    Covariant (Frame.lowTable p S κ D j : CollisionTable n m g σ (j+1)) := by
  intro π w
  simp only [Frame.lowTable, permOp_low, raw_covariant p S κ D j π]

def Equivariant (F : GeneratorTable n m g σ) : Prop :=
  ∀ π : Equiv.Perm (Fin n), ∀ s t, permOp π (F s t) = F (s.map (renameLabel π).toEmbedding) t

variable [Fintype σ] [DecidableEq σ]

theorem rotation_equivariant (q : ℕ) :
    Equivariant (Frame.rotationTerms p S κ D q : GeneratorTable n m g σ) := by
  intro π s t
  simp only [Frame.rotationTerms, map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun X : Op n m g => (-(t : ℂ)^j) • X)
      ((inverse_covariant p S κ D j).grouped π s)

theorem central_equivariant (q : ℕ) :
    Equivariant (Frame.centralTerms p S κ D q : GeneratorTable n m g σ) := by
  intro π s t
  rw [Frame.centralTerms, Frame.centralTerms, permOp_normalized]
  congr 1
  rw [Frame.centralPiece, Frame.centralPiece, map_sum]
  exact Finset.sum_congr rfl fun j _ => (Covariant.center
    (inverse_covariant p S κ D) (low_covariant p S κ D) j).grouped π s

theorem bare_equivariant :
    Equivariant (Frame.bareTerms p S κ : GeneratorTable n m g σ) := by
  intro π s t
  rw [Frame.bareTerms, Frame.bareTerms, permOp_normalized, Frame.barePiece, Frame.barePiece,
    (one_covariant p S).grouped π s]

end CoulombDynamics.Workspace.Borrow
