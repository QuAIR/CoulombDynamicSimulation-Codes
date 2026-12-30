module

public import CoulombDynamics.Workspace.Borrow.Controlled

/-!
# Prefix equalities in linear space and time

Starting with a fixed true flag, each Toffoli computes the next prefix
bit into a fresh zero wire. The final flag tests the entire word.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution

variable {w : ℕ}

abbrev CheckWires (w : ℕ) := Fin w ⊕ Fin (w+1)

def agrees (a x : Word w) (n : ℕ) : Prop := ∀ i : Fin w, i.val < n → x i = a i

instance (a x : Word w) (n : ℕ) : Decidable (agrees a x n) := by
  unfold agrees
  infer_instance

theorem agrees_succ (a x : Word w) (i : Fin w) :
    agrees a x (i.val + 1) ↔ agrees a x i.val ∧ x i = a i := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h i (by omega)⟩
  rintro ⟨h,he⟩ j hj
  by_cases hji : j = i
  · subst j
    exact he
  exact h j (by omega)

def flags (a x : Word w) (n : ℕ) (j : Fin (w+1)) : Bit :=
  if j.val ≤ n ∧ agrees a x j.val then 1 else 0

def frame (a x : Word w) (n : ℕ) : Bits (CheckWires w) := Sum.elim x (flags a x n)

theorem flag_true (a x : Word w) (n : ℕ) (i : Fin (w+1)) :
    flags a x n i = 1 ↔ i.val ≤ n ∧ agrees a x i.val := by simp [flags]

theorem flag_last (a x : Word w) : flags a x w (Fin.last w) = 1 ↔ x = a := by
  rw [flag_true, Fin.val_last]
  exact ⟨fun h => funext fun i => h.2 i i.isLt, fun e => ⟨le_rfl,fun i _ => congrFun e i⟩⟩

theorem flag_next (a x : Word w) (i : Fin w) :
    flags a x (i.val+1) i.succ =
      if flags a x i.val i.castSucc = 1 ∧ x i = a i then 1 else 0 := by
  conv_rhs => simp only [flag_true, Fin.val_castSucc]
  simp [flags, agrees_succ]

theorem flag_old (a x : Word w) (i : Fin w) (j : Fin (w+1)) (h : j ≠ i.succ) :
    flags a x (i.val+1) j = flags a x i.val j := by
  have hne : j.val ≠ i.val + 1 := fun e => h (Fin.ext e)
  have he : j.val ≤ i.val+1 ↔ j.val ≤ i.val := by omega
  simp only [flags, he]

def scanStep (a : Word w) (i : Fin w) : Code (CheckWires w) :=
  twoBit (.inr i.succ) (.inr i.castSucc) (.inl i)
    (fun e => by have := congrArg Fin.val (Sum.inr.inj e); simp at this)
    (by simp) (by simp) 1 (a i)

def scan (a : Word w) : ℕ → Code (CheckWires w)
  | 0 => [.one (.inr 0) notPulse]
  | i+1 => scan a i ++ if hi : i < w then scanStep a ⟨i,hi⟩ else []

theorem scan_length (a : Word w) {j : ℕ} (hj : j ≤ w) : (scan a j).length = 5*j+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [scan, List.length_append, ih (by omega), dite_eq_left (by omega : j < w),
      scanStep, length_twoBit]
    omega

theorem scan_start (a x : Word w) :
    Moves (scan a 0) (Sum.elim x 0) (frame a x 0) := by
  rw [scan]
  convert (Moves.single (x := Sum.elim x (0 : Word (w+1))) (t := .inr 0)) using 1
  funext j
  rcases j with i|i
  · rw [Function.update_of_ne (by simp)]
    rfl
  by_cases hi : i = 0
  · subst i
    rw [Function.update_self]
    simp [frame, flags, agrees]
    rfl
  rw [Function.update_of_ne (by simpa using hi)]
  have hn : i.val ≠ 0 := fun e => hi (Fin.ext e)
  have hi' : ¬ i.val ≤ 0 := by omega
  simp [frame, flags, hi']

theorem scan_step (a x : Word w) (i : Fin w) :
    Moves (scanStep a i) (frame a x i.val) (frame a x (i.val+1)) := by
  unfold scanStep
  convert twoBit_moves _ _ _ _ _ _ _ _ (frame a x i.val) using 1
  have hz : frame a x i.val (.inr i.succ) = 0 := by simp [frame, flags]
  rw [conditionalFlip, hz, show flipBit 0 = 1 by rfl]
  change _ = if flags a x i.val i.castSucc = 1 ∧ x i = a i then _ else _
  funext j
  rcases j with j|j
  · split <;> simp [frame]
  by_cases hj : j = i.succ
  · subst j
    split
    · rw [Function.update_self]
      change flags _ _ _ _ = _
      rw [flag_next, ite_eq_left (by assumption)]
    rw [hz]
    change flags _ _ _ _ = _
    rw [flag_next, ite_eq_right (by assumption)]
  split <;> simp [frame, hj, flag_old a x i j hj]

theorem scan_moves (a x : Word w) {j : ℕ} (hj : j ≤ w) :
    Moves (scan a j) (Sum.elim x 0) (frame a x j) := by
  induction j with
  | zero => exact scan_start _ _
  | succ j ih =>
    rw [scan, dite_eq_left (by omega : j < w)]
    exact (ih (by omega)).append (scan_step a x ⟨j,by omega⟩)

end CoulombDynamics.Workspace.Borrow
