module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.First

/-!
# Coherent dispatch at the pivot

The list of instructions and its length are fixed before the input is
chosen. A complete pass also covers the branch with no set bit.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution

variable {D : Type} {w : ℕ}

def casesList (f : Fin w → Code D) (l : List (Fin w)) : Code (D ⊕ Fin (w+1)) :=
  l.flatMap fun i => select (f i) i

def dispatch (f : Fin w → Code D) : Code (D ⊕ Fin (w+1)) := casesList f (Address.entries _)

theorem flatMap_cost {α : Type} (f : α → Code D) {k : ℕ} (h : ∀ i, (f i).length ≤ k)
    (l : List α) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h a
    omega

theorem dispatch_length (f : Fin w → Code D) {k : ℕ} (h : ∀ i, (f i).length ≤ k) :
    (dispatch f).length ≤ w * (25*k) := by
  have he : ((Address.entries _) : List (Fin w)).length = w := by simp
  exact le_trans (flatMap_cost _ (fun i => (select_length _ i).trans (Nat.mul_le_mul_left _ (h i)))
    (Address.entries _)) (by rw [he])

variable [Fintype D] [DecidableEq D]

theorem casesList_idle (f : Fin w → Code D) (x : Bits D) {d : Word w} {l : List (Fin w)}
    (h : ∀ i ∈ l, ¬ IsFirst d i) :
    Moves (casesList f l) (Sum.elim x (flags 0 d w)) (Sum.elim x (flags 0 d w)) := by
  induction l with
  | nil => exact Moves.nil _
  | cons a l ih =>
    exact (select_idle _ _ (h a List.mem_cons_self)).append
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem casesList_active (f : Fin w → Code D) {x y : Bits D} {d : Word w} {i : Fin w}
    (hi : IsFirst d i) (h : Moves (f i) x y)
    {l : List (Fin w)} (hl : l.Nodup) (hm : i ∈ l) :
    Moves (casesList f l) (Sum.elim x (flags 0 d w)) (Sum.elim y (flags 0 d w)) := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hm with he | hm
    · subst a
      exact (select_active hi h).append (casesList_idle f y (l:=l)
        (fun j hj hfirst => ha ((isFirst_unique hfirst hi) ▸ hj)))
    have hne : ¬ IsFirst d a := fun he => ha ((isFirst_unique hi he) ▸ hm)
    exact (select_idle _ _ hne).append (ih hl hm)

theorem dispatch_idle (f : Fin w → Code D) (x : Bits D) :
    Moves (dispatch f) (Sum.elim x (flags 0 0 w)) (Sum.elim x (flags 0 0 w)) :=
  casesList_idle _ _ (fun _ _ h => zero_ne_one h.1)

theorem dispatch_active (f : Fin w → Code D) {x y : Bits D} {d : Word w} {i : Fin w}
    (hi : IsFirst d i) (h : Moves (f i) x y) :
    Moves (dispatch f) (Sum.elim x (flags 0 d w)) (Sum.elim y (flags 0 d w)) :=
  casesList_active f hi h (Address.nodup _) (by simp)

end CoulombDynamics.Workspace.Borrow
