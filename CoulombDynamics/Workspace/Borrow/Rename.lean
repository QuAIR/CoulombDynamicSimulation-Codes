module

public import CoulombDynamics.Frame.Bare
public import CoulombDynamics.Model.Exchange

/-!
# Relabeling the oriented collision table

An electronic pair is stored only when its first index is smaller than
the second. A permutation that reverses their order must also reverse
the endpoints of the relabeled edge. The same correction maps padded
zero entries to padded zero entries.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Matrix
open CoulombDynamics.Model (Parameters Config Op permOp idx)
open CoulombDynamics.Frame (Label Edge Assignment Charges collision energy)

variable {n m g k : ℕ} {σ : Type*}

def renameLabel (π : Equiv.Perm (Fin n)) : Equiv.Perm (Label n σ) :=
  Equiv.sumCongr π (Equiv.refl σ)

def renameEdge (π : Equiv.Perm (Fin n)) : Edge n σ → Edge n σ
  | (.inl i,.inl j) =>
    if i < j ↔ π i < π j then (.inl (π i),.inl (π j)) else (.inl (π j),.inl (π i))
  | (a,b) => (renameLabel π a,renameLabel π b)

theorem rename_inverse (π : Equiv.Perm (Fin n)) (e : Edge n σ) :
    renameEdge π.symm (renameEdge π e) = e := by
  rcases e with ⟨i|i,j|j⟩
  · by_cases h : i < j ↔ π i < π j
    · simp only [renameEdge, ite_eq_left h, Equiv.symm_apply_apply, ite_eq_left h.symm]
    have he : ¬ (π j < π i ↔ j < i) := by
      intro he
      apply h
      rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, π.injective.eq_iff, he]
    simp only [renameEdge, ite_eq_right h, Equiv.symm_apply_apply, ite_eq_right he]
  all_goals simp [renameEdge, renameLabel]

def edgePerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n σ) where
  toFun := renameEdge π
  invFun := renameEdge π.symm
  left_inv := rename_inverse π
  right_inv := rename_inverse π.symm

def assignmentPerm (k : ℕ) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Assignment (Label n σ) k) :=
  Equiv.arrowCongr (Equiv.refl _) (edgePerm π)

@[simp] theorem assignmentPerm_apply (π : Equiv.Perm (Fin n))
    (w : Assignment (Label n σ) k) (i : Fin k) :
    assignmentPerm k π w i = renameEdge π (w i) := rfl

theorem rename_endpoints (π : Equiv.Perm (Fin n)) (e : Edge n σ) (a : Label n σ) :
    (a = (renameEdge π e).1 ∨ a = (renameEdge π e).2) ↔
      a = renameLabel π e.1 ∨ a = renameLabel π e.2 := by
  rcases e with ⟨i|i,j|j⟩
  · simp only [renameEdge]
    split
    · rfl
    exact or_comm
  all_goals rfl

theorem rename_touched [DecidableEq σ] (π : Equiv.Perm (Fin n))
    (w : Assignment (Label n σ) k) :
    Frame.touched (assignmentPerm k π w) =
      (Frame.touched w).map (renameLabel π).toEmbedding := by
  ext a
  simp only [Frame.mem_touched, Finset.mem_map, assignmentPerm_apply, rename_endpoints,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i,hi|hi⟩
    · exact ⟨_,⟨i,Or.inl rfl⟩,hi.symm⟩
    exact ⟨_,⟨i,Or.inr rfl⟩,hi.symm⟩
  rintro ⟨b,⟨i,hi|hi⟩,rfl⟩
  · exact ⟨i,Or.inl (congrArg _ hi)⟩
  exact ⟨i,Or.inr (congrArg _ hi)⟩

theorem permOp_collision (π : Equiv.Perm (Fin n)) (p : Parameters) (S : Charges σ)
    (e : Edge n σ) :
    permOp π (collision p S e : Op n m g) = collision p S (renameEdge π e) := by
  rcases e with ⟨i|i,j|j⟩
  · simp only [collision, renameEdge]
    rcases lt_trichotomy i j with h | h | h
    · rcases lt_or_gt_of_ne (π.injective.ne h.ne) with he | he
      · simp [h, he, Model.permOp_pair]
      simp [h, he, he.not_gt, Model.permOp_pair, Model.pair_symm p (π i) (π j)]
    · subst j
      simp
    rcases lt_or_gt_of_ne (π.injective.ne h.ne.symm) with he | he
    · simp [h.not_gt, he, he.not_gt]
    simp [h.not_gt, he.not_gt]
  · simp only [collision, renameEdge, renameLabel, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, Equiv.refl_apply, Frame.source, Frame.edgeOp, map_sum, map_smul,
      Model.permOp_shift, Model.kick_permute]
  all_goals simp [collision, renameEdge, renameLabel]

theorem perm_energy (π : Equiv.Perm (Fin n)) (κ : ℝ) (x : Config n m g) :
    energy κ (x ∘ π) = energy κ x := by
  unfold energy
  exact congrArg _ (Equiv.sum_comp π (fun i => Model.sq (idx (x i).1)))

theorem permOp_gap (π : Equiv.Perm (Fin n)) (κ D : ℝ) (X : Op n m g) :
    permOp π (Frame.invGap (energy κ) D X) = Frame.invGap (energy κ) D (permOp π X) := by
  ext
  simp only [Model.permOp_apply, Frame.invGap_apply, perm_energy]

theorem permOp_low (π : Equiv.Perm (Fin n)) (κ D : ℝ) (X : Op n m g) :
    permOp π (Frame.low (energy κ) D X) = Frame.low (energy κ) D (permOp π X) := by
  ext
  simp only [Model.permOp_apply, Frame.low_apply, perm_energy]

theorem permOp_normalized (π : Equiv.Perm (Fin n)) (κ : ℝ) (X : Op n m g) (d t : ℝ) :
    permOp π (Frame.normalized (Frame.kinetic (energy κ)) X d t) =
      Frame.normalized (Frame.kinetic (energy κ)) (permOp π X) d t := by
  ext
  simp only [Model.permOp_apply, Frame.normalized_kinetic_apply, perm_energy]

end CoulombDynamics.Workspace.Borrow
