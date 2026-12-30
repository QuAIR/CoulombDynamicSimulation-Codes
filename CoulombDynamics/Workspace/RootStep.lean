module

public import CoulombDynamics.Workspace.Multiply
public import Mathlib.Data.Nat.Sqrt

/-!
# Testing a candidate square root without overflow
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution

variable {w : ℕ}

def squareWide (w : ℕ) : Network (Fin w) (Fin (w+w)) :=
  ((resize w (w+w)).fork (resize w (w+w))).thenNet (mul (w+w))

@[simp] theorem value_squareWide (x : Word w) :
    value ((squareWide w).run x) = value x * value x := by
  rw [squareWide, run_thenNet, run_fork, value_mul, value_resize _ (by omega)]
  exact Nat.mod_eq_of_lt (by rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (value_lt x) (value_lt x))

def testRoot (w : ℕ) : Network (Pair w) Unit :=
  let a := (route Sum.inl).thenNet (resize w (w+w))
  let b := (route Sum.inr).thenNet (squareWide w)
  (a.fork b).thenNet (ge (w+w))

theorem run_testRoot (x c : Word w) :
    (testRoot w).run (Sum.elim x c) () = if value c ≤ Nat.sqrt (value x) then 1 else 0 := by
  rw [testRoot, run_thenNet, run_fork, run_thenNet, run_thenNet, run_ge, value_squareWide,
    value_resize _ (by omega)]
  simp only [Nat.le_sqrt, run_route]
  rfl

def candidate (i : Fin w) : Network (Pair w) (Fin w) :=
  ((route Sum.inr).fork (constant _ (digits w (2^i.rev.val)))).thenNet (add w)

def pickRoot (w : ℕ) : Network (Pair w ⊕ Fin w) (Pair w) :=
  let trial := (route (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)).thenNet (testRoot w)
  let choose := select (.inr ()) (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inl ∘ Sum.inr)
  let best := ((route id).fork trial).thenNet choose
  (route (Sum.inl ∘ Sum.inl)).fork best

def rootStep (i : Fin w) := ((route id).fork (candidate i)).thenNet (pickRoot w)

theorem run_pickRoot (x r c : Word w) :
    (pickRoot w).run (Sum.elim (Sum.elim x r) c) =
    Sum.elim x (if value c ≤ Nat.sqrt (value x) then c else r) := by
  have he : Sum.elim (Sum.elim x r) c ∘ (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) =
      Sum.elim x c := by
    funext i
    cases i <;> rfl
  simp only [pickRoot, run_fork, run_route, run_thenNet, run_select, he, Sum.elim_inr,
    run_testRoot]
  split <;> simp <;> rfl

theorem run_rootStep (i : Fin w) (x r : Word w) :
    let c := digits w (value r + 2^i.rev.val)
    (rootStep i).run (Sum.elim x r) =
      Sum.elim x (if value c ≤ Nat.sqrt (value x) then c else r) := by
  have he : 2^i.rev.val < (2:ℕ)^w := Nat.pow_lt_pow_right (by decide) i.rev.isLt
  rw [rootStep, run_thenNet, run_fork, run_route, Function.comp_id, candidate, run_thenNet,
    run_fork, run_constant, run_route, run_add, value_digits, Nat.mod_eq_of_lt he, run_pickRoot]
  rfl

theorem size_testRoot (w : ℕ) :
    (testRoot w).size ≤ 104*w^3 + 376*w^2 + 204*w + 7 := by
  simp only [testRoot, squareWide, size_thenNet, size_fork, size_route, size_resize,
    Fintype.card_sum, Fintype.card_fin]
  nlinarith [size_ge (w+w), size_mul (w+w)]

theorem size_rootStep (i : Fin w) :
    (rootStep i).size ≤ 104*w^3 + 389*w^2 + 310*w + 14 := by
  have h := size_select (I:=(Pair w ⊕ Fin w) ⊕ Unit) (.inr ())
    (Sum.inl ∘ Sum.inr : Fin w → _) (Sum.inl ∘ Sum.inl ∘ Sum.inr)
  simp only [rootStep, pickRoot, candidate, size_thenNet, size_fork, size_route, size_constant,
    Pair, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  nlinarith [size_testRoot w, size_add w]

end CoulombDynamics.Workspace.Network
