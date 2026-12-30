module

public import CoulombDynamics.Workspace.Borrow.Equal

/-!
# Selecting the first set bit

Adjacent flags of the zero-prefix scan change from 1 to 0 exactly once
for any nonzero word. A zero word has no such transition. This provides
a coherent pivot without another array of flags.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution

variable {W D : Type} {w : ℕ}

def twoFlags (i j : W) (h : i ≠ j) : ((D ⊕ Unit) ⊕ Unit) ↪ D ⊕ W where
  toFun
    | .inl (.inl a) => .inl a
    | .inl (.inr _) => .inr i
    | .inr _ => .inr j
  inj' := by rintro ((a|a)|a) ((b|b)|b) he <;> simp_all

def onDrop (q : Code D) (i j : W) (h : i ≠ j) : Code (D ⊕ W) :=
  Code.onWires (twoFlags i j h) (Code.control 0 (Code.control 1 q))

theorem onDrop_length (q : Code D) (i j : W) (h : i ≠ j) :
    (onDrop q i j h).length ≤ 25 * q.length := by
  rw [onDrop, Code.length_onWires]
  have := Code.length_control 0 (Code.control 1 q)
  have := Code.length_control 1 q
  omega

section

variable [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]

theorem onDrop_active {q : Code D} {x y : Bits D} {z : Bits W} {i j : W} {h : i ≠ j}
    (hq : Moves q x y) (hi : z i = 1) (hj : z j = 0) :
    Moves (onDrop q i j h) (Sum.elim x z) (Sum.elim y z) := by
  apply Moves.onWires
  · exact control_active _ hj hj (control_active _ hi hi hq)
  rw [rest_eq_iff]
  rintro (k|k) hk
  · exact False.elim (hk ⟨.inl (.inl k),rfl⟩)
  rfl

theorem onDrop_idle (q : Code D) (x : Bits D) {z : Bits W} {i j : W} {h : i ≠ j}
    (hz : ¬ (z i = 1 ∧ z j = 0)) :
    Moves (onDrop q i j h) (Sum.elim x z) (Sum.elim x z) := by
  apply Moves.onWires
  · by_cases hj : z j = 0
    · exact control_active _ hj hj (control_inactive _ (fun hi => hz ⟨hi,hj⟩))
    exact control_inactive _ hj
  rfl

end

def IsFirst (d : Word w) (i : Fin w) : Prop := d i = 1 ∧ agrees 0 d i.val

theorem isFirst_iff (d : Word w) (i : Fin w) :
    IsFirst d i ↔ flags 0 d w i.castSucc = 1 ∧ flags 0 d w i.succ = 0 := by
  have he : flags 0 d w i.succ = 0 ↔ ¬ agrees 0 d (i.val+1) := by
    simp [flags, Nat.succ_le_of_lt i.isLt]
  rw [he, flag_true, Fin.val_castSucc, agrees_succ]
  have hi : d i = 1 ↔ d i ≠ 0 := by generalize d i = b; fin_cases b <;> decide
  simp only [IsFirst, hi, i.isLt.le, true_and, Pi.zero_apply]
  tauto

theorem isFirst_unique {d : Word w} {i j : Fin w} (hi : IsFirst d i) (hj : IsFirst d j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (one_ne_zero (hi.1.symm.trans (hj.2 i h)))
  · exact h
  exact False.elim (one_ne_zero (hj.1.symm.trans (hi.2 j h)))

theorem isFirst_exists {d : Word w} (hd : d ≠ 0) : ∃ i, IsFirst d i := by
  let S := Finset.univ.filter fun i => d i ≠ 0
  have hs : S.Nonempty := by
    by_contra hn
    exact hd (funext fun i => by
      by_contra hi
      exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  let i := S.min' hs
  have hi : d i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hs)).2
  refine ⟨i, ?_, ?_⟩
  · revert hi
    generalize d i = b
    fin_cases b <;> decide
  intro j hj
  by_contra h
  have hj' : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  exact not_le_of_gt (show j < i from hj) (Finset.min'_le S j hj')

def select (q : Code D) (i : Fin w) : Code (D ⊕ Fin (w+1)) :=
  onDrop q i.castSucc i.succ (fun e => by have := congrArg Fin.val e; simp at this)

theorem select_length (q : Code D) (i : Fin w) : (select q i).length ≤ 25 * q.length :=
  onDrop_length _ _ _ _

variable [Fintype D] [DecidableEq D]

theorem select_active {q : Code D} {x y : Bits D} {d : Word w} {i : Fin w}
    (hi : IsFirst d i) (hq : Moves q x y) :
    Moves (select q i) (Sum.elim x (flags 0 d w)) (Sum.elim y (flags 0 d w)) :=
  onDrop_active hq ((isFirst_iff d i).mp hi).1 ((isFirst_iff d i).mp hi).2

theorem select_idle (q : Code D) (x : Bits D) {d : Word w} {i : Fin w}
    (hi : ¬ IsFirst d i) :
    Moves (select q i) (Sum.elim x (flags 0 d w)) (Sum.elim x (flags 0 d w)) :=
  onDrop_idle _ _ (mt (isFirst_iff d i).mpr hi)

end CoulombDynamics.Workspace.Borrow
