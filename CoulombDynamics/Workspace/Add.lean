module

public import CoulombDynamics.Workspace.Ripple

/-!
# Word addition, subtraction and comparison
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution

variable {w : ℕ}

def add (w : ℕ) : Network (Pair w) (Fin w) :=
  (ripple w 0).thenNet (route Sum.inl)

theorem value_add (x y : Word w) :
    value ((add w).run (Sum.elim x y)) = (value x + value y) % 2^w := by
  have h := ripple_correct x y 0
  dsimp only at h
  rw [Fin.val_zero, add_zero] at h
  rw [← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (value_lt _)]
  rfl

theorem run_add (x y : Word w) :
    (add w).run (Sum.elim x y) = digits w (value x + value y) := by
  apply value_injective
  rw [value_add, value_digits]

def invert (w : ℕ) : Network (Fin w) (Fin w) :=
  bundle (fun i => (bit i).negate)

@[simp] theorem run_invert (x : Word w) : (invert w).run x = complement x := by
  funext i
  simp [invert, complement]

/-- Sum the first input, the bitwise complement of the second and a
carry-in of one. The last bit is one exactly when no borrow occurred. -/
def difference (w : ℕ) : Network (Pair w) (Fin w ⊕ Unit) :=
  ((route Sum.inl).fork ((route Sum.inr).thenNet (invert w))).thenNet (ripple w 1)

def sub (w : ℕ) : Network (Pair w) (Fin w) :=
  (difference w).thenNet (route Sum.inl)

def ge (w : ℕ) : Network (Pair w) Unit :=
  (difference w).thenNet (route Sum.inr)

theorem difference_correct (x y : Word w) :
    value ((sub w).run (Sum.elim x y)) + value y +
    2^w * ((ge w).run (Sum.elim x y) ()).val = value x + 2^w := by
  have he : (difference w).run (Sum.elim x y) = (ripple w 1).run
      (Sum.elim x (complement y)) := by
    simp only [difference, run_thenNet, run_fork, run_route, run_invert]
    rfl
  simp only [sub, ge, run_thenNet, he, run_route, Function.comp_apply]
  have h := ripple_correct x (complement y) 1
  have hc := value_complement y
  dsimp only at h
  rw [Fin.val_one] at h
  omega

theorem run_ge (x y : Word w) :
    (ge w).run (Sum.elim x y) () = if value y ≤ value x then 1 else 0 := by
  have h := difference_correct x y
  have ht := value_lt ((sub w).run (Sum.elim x y))
  generalize (ge w).run (Sum.elim x y) () = b at h ⊢
  fin_cases b <;> simp at h ⊢ <;> omega

theorem value_sub (x y : Word w) :
    value ((sub w).run (Sum.elim x y)) =
      if value y ≤ value x then value x - value y else value x + 2^w - value y := by
  have h := difference_correct x y
  rw [run_ge] at h
  split <;> rename_i he <;> simp [he] at h <;> omega

theorem value_sub_of_le (x y : Word w) (h : value y ≤ value x) :
    value ((sub w).run (Sum.elim x y)) = value x - value y := by
  rw [value_sub, ite_eq_left h]

def equal (w : ℕ) : Network (Pair w) Unit :=
  (ge w).times ((route (Equiv.sumComm _ _)).thenNet (ge w))

theorem run_equal (x y : Word w) :
    (equal w).run (Sum.elim x y) () = if x = y then 1 else 0 := by
  have he : Sum.elim x y ∘ (Equiv.sumComm (Fin w) (Fin w)) = Sum.elim y x := by
    funext i
    cases i <;> rfl
  rw [equal, run_times, run_thenNet, run_route, he, run_ge, run_ge]
  by_cases h : x = y
  · simp [h]
  have hn := (value_injective w).ne h
  rw [ite_eq_right h]
  split_ifs <;> first | rfl | omega

theorem size_add (w : ℕ) : (add w).size ≤ 12*w^2 + 61*w + 6 := by
  simp [add]
  have := size_ripple w 0
  omega

theorem size_invert (w : ℕ) : (invert w).size ≤ w*(6+w+1) := by
  apply size_bundle
  intro i
  simp

theorem size_difference (w : ℕ) : (difference w).size ≤ 13*w^2 + 71*w + 5 := by
  simp only [difference, size_thenNet, size_fork, size_route, Fintype.card_sum, Fintype.card_fin]
  nlinarith [size_ripple w 1, size_invert w]

theorem size_sub (w : ℕ) : (sub w).size ≤ 13*w^2 + 73*w + 6 := by
  simp [sub]
  have := size_difference w
  omega

theorem size_ge (w : ℕ) : (ge w).size ≤ 13*w^2 + 72*w + 7 := by
  simp [ge]
  have := size_difference w
  omega

theorem size_equal (w : ℕ) : (equal w).size ≤ 26*w^2 + 148*w + 21 := by
  simp [equal]
  have := size_ge w
  omega

end CoulombDynamics.Workspace.Network
