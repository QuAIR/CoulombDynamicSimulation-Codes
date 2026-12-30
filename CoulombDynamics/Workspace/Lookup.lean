module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Nonzero
public import CoulombDynamics.Workspace.Angles

/-!
# Coherent linear scans over a finite address book

Each possible processor is placed behind an equality control, including
the cost of producing and clearing that control. An unassigned word makes
the entire scan act as the identity.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Scan

open Execution Borrow

variable {I A : Type} {w : ℕ}

abbrev Port (A : Type) (w : ℕ) := A ⊕ CheckWires w

def visit (e : I ↪ Word w) (p : I → Code A) (i : I) : Code (Port A w) :=
  onEqual (p i) (e i)

def lookup [Fintype I] [Address I] (e : I ↪ Word w) (p : I → Code A) : Code (Port A w) :=
  sweep (visit e p)

theorem lookup_length [Fintype I] [Address I] (e : I ↪ Word w) (p : I → Code A) {B : ℕ}
    (h : ∀ i, (p i).length ≤ B) :
    (lookup e p).length ≤ Fintype.card I * (10*w+2+5*B) := by
  rw [lookup, length_sweep]
  calc
    _ ≤ ∑ _ : I, (10*w+2+5*B) := Finset.sum_le_sum fun i _ =>
      (onEqual_length (p i) (e i)).trans (by gcongr; exact h i)
    _ = _ := by simp

variable [Fintype A] [DecidableEq A]

theorem hit [DecidableEq I] (e : I ↪ Word w) (p : I → Code A) (f : I → Bits A → Bits A)
    (h : ∀ i x, Moves (p i) x (f i x)) (i : I) (x : Bits A) (l : List I) (hl : l.Nodup) :
    Moves (sequential (visit e p) l) (triple x (e i) 0)
      (triple (if i ∈ l then f i x else x) (e i) 0) := by
  induction l generalizing x with
  | nil => simp [sequential]
  | cons j l ih =>
    obtain ⟨hj,htail⟩ := List.nodup_cons.mp hl
    rw [sequential, List.flatMap_cons]
    have hg := onEqual_moves (h j x) (e j) (e i)
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl] at hg
      have ht := ih (f i x) htail
      rw [ite_eq_right hj] at ht
      rw [ite_eq_left List.mem_cons_self]
      exact hg.append ht
    rw [ite_eq_right (e.injective.ne he)] at hg
    simpa only [List.mem_cons, he, false_or] using! hg.append (ih x htail)

theorem miss (e : I ↪ Word w) (p : I → Code A) (f : I → Bits A → Bits A)
    (h : ∀ i x, Moves (p i) x (f i x)) (b : Word w) (hb : b ∉ Set.range e)
    (x : Bits A) (l : List I) :
    Moves (sequential (visit e p) l) (triple x b 0) (triple x b 0) := by
  induction l with
  | nil => exact Moves.nil _
  | cons j l ih =>
    rw [sequential, List.flatMap_cons]
    have hg := onEqual_moves (h j x) (e j) b
    rw [ite_eq_right (show b ≠ e j from fun he => hb ⟨j,he.symm⟩)] at hg
    exact hg.append ih

theorem lookup_moves [Fintype I] [Address I] (e : I ↪ Word w) (p : I → Code A) (f : I → Bits A → Bits A)
    (h : ∀ i x, Moves (p i) x (f i x)) (i : I) (x : Bits A) :
    Moves (lookup e p) (triple x (e i) 0) (triple (f i x) (e i) 0) := by
  classical
  simpa [lookup, sweep] using hit e p f h i x (Address.entries _) (Address.nodup _)

theorem lookup_miss [Fintype I] [Address I] (e : I ↪ Word w) (p : I → Code A) (f : I → Bits A → Bits A)
    (h : ∀ i x, Moves (p i) x (f i x)) (b : Word w) (hb : b ∉ Set.range e)
    (x : Bits A) : Moves (lookup e p) (triple x b 0) (triple x b 0) :=
  miss e p f h b hb x _

end CoulombDynamics.Workspace.Scan
