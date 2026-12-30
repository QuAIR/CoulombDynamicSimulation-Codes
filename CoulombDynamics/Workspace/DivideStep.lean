module

public import CoulombDynamics.Workspace.Multiply

/-!
# One restoring division step
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution

variable {w : ℕ}

abbrev DivState (w : ℕ) := Pair w ⊕ Pair w
abbrev Trial (w : ℕ) := DivState w ⊕ Fin w ⊕ Unit

def divState (x y q r : Word w) : Bits (DivState w) := triple (Sum.elim x y) q r

def shiftRem (i : Fin w) : Network (DivState w) (DivState w) :=
  let shift := (route (Sum.elim (Sum.inr ∘ Sum.inr) (fun _ => .inl (.inl i.rev)))).thenNet
    (doublePlus w)
  (route Sum.inl).fork ((route (Sum.inr ∘ Sum.inl)).fork shift)

def trial (w : ℕ) : Network (DivState w) (Trial w) :=
  let arg : Pair w → DivState w := Sum.elim (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inr)
  (route id).fork ((route arg).thenNet (difference w))

def restore (w : ℕ) : Network (Trial w) (DivState w) :=
  let flag : Trial w := .inr (.inr ())
  let q : Fin w → Trial w := Sum.inl ∘ Sum.inr ∘ Sum.inl
  let r : Fin w → Trial w := Sum.inl ∘ Sum.inr ∘ Sum.inr
  let d : Fin w → Trial w := Sum.inr ∘ Sum.inl
  (route (Sum.inl ∘ Sum.inl)).fork
    (((route (Sum.elim q (fun _ => flag))).thenNet (doublePlus w)).fork (select flag d r))

def divideStep (i : Fin w) := ((shiftRem i).thenNet (trial w)).thenNet (restore w)

theorem run_shiftRem (i : Fin w) (x y q r : Word w) :
    (shiftRem i).run (divState x y q r) =
    divState x y q (digits w (2*value r + (x i.rev).val)) := by
  have he : divState x y q r ∘
      (Sum.elim (Sum.inr ∘ Sum.inr) (fun _ : Unit => .inl (.inl i.rev))) =
      Sum.elim r (fun _ => x i.rev) := by
    funext j
    cases j <;> rfl
  simp only [shiftRem, run_fork, run_route, run_thenNet, he, run_doublePlus]
  rfl

theorem run_trial (x y q r : Word w) :
    (trial w).run (divState x y q r) =
      Sum.elim (divState x y q r) ((difference w).run (Sum.elim r y)) := by
  have he : divState x y q r ∘
      (Sum.elim (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) = Sum.elim r y := by
    funext j
    cases j <;> rfl
  simp only [trial, run_fork, run_route, run_thenNet, he]
  rfl

theorem run_restore (x y q r : Word w) (d : Bits (Fin w ⊕ Unit)) :
    (restore w).run (Sum.elim (divState x y q r) d) =
    divState x y (digits w (2*value q + (d (.inr ())).val))
      (if d (.inr ()) = 1 then d ∘ Sum.inl else r) := by
  have he : Sum.elim (divState x y q r) d ∘
      (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl) (fun _ : Unit => .inr (.inr ()))) =
      Sum.elim q (fun _ => d (.inr ())) := by
    funext j
    cases j <;> rfl
  simp only [restore, run_fork, run_thenNet, run_route, run_select, he, run_doublePlus]
  rfl

theorem run_divideStep (i : Fin w) (x y q r : Word w) :
    let t := digits w (2*value r + (x i.rev).val)
    (divideStep i).run (divState x y q r) =
      if value y ≤ value t then divState x y (digits w (2*value q+1))
        ((sub w).run (Sum.elim t y)) else divState x y (digits w (2*value q)) t := by
  intro t
  rw [divideStep, run_thenNet, run_thenNet, run_shiftRem, run_trial, run_restore]
  have he : (difference w).run (Sum.elim t y) (.inr ()) =
     (if value y ≤ value t then 1 else 0) := run_ge t y
  dsimp only [t] at he ⊢
  rw [he]
  split <;> simp [sub]

theorem size_divideStep (i : Fin w) :
    (divideStep i).size ≤ 14*w^2 + 130*w + 15 := by
  have hs := size_select (I:=Trial w) (.inr (.inr ()))
    (Sum.inr ∘ Sum.inl : Fin w → Trial w) (Sum.inl ∘ Sum.inr ∘ Sum.inr)
  simp only [divideStep, shiftRem, trial, restore, size_thenNet, size_fork, size_route,
    size_doublePlus, Trial, DivState, Pair, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  nlinarith [size_difference w]

end CoulombDynamics.Workspace.Network
