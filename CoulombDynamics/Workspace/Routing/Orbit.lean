module

public import CoulombDynamics.Workspace.Routing.Swap
public import CoulombDynamics.Workspace.Routing.Guard
public import CoulombDynamics.Workspace.Borrow.Choice

/-!
# A list of disjoint transpositions for an involution

We visit the smaller member of each nontrivial orbit. The same argument
covers fixed permutations and swaps selected by reversible predicates.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow
open scoped Classical

variable {n : ℕ} {I W : Type} (p : Fin n → Fin n) (P : Fin n → Prop)

def mask (j : Fin n) := if P j then p j else j

def patch (l : List (Fin n)) (j : Fin n) :=
  if min j (p j) ∈ l ∧ P j then p j else j

def orbits : List (Fin n) := (List.finRange n).filter fun i => decide (i < p i)

@[simp] theorem mem_orbits (i : Fin n) : i ∈ orbits p ↔ i < p i := by simp [orbits]

theorem patch_full (hp : Function.Involutive p) : patch p P (orbits p) = mask p P := by
  funext j
  unfold patch mask
  rcases lt_trichotomy j (p j) with h | h | h
  · simp [min_eq_left h.le,h]
  · rw [show p j = j from h.symm]; simp
  simp [min_eq_right h.le,hp j,h]

variable {p P}

theorem patch_cons (hp : Function.Involutive p) (hP : ∀ j, P (p j) ↔ P j)
    {l : List (Fin n)} {i : Fin n} (hi : i < p i) (hn : i ∉ l) :
    patch p P (i::l) = (if P i then ⇑(Equiv.swap i (p i)) else id) ∘ patch p P l := by
  funext j
  by_cases hj : j = i
  · subst j
    by_cases h : P i <;> simp [patch,h,min_eq_left hi.le,hn]
  by_cases hj' : j = p i
  · subst j
    by_cases h : P i <;> simp [patch,h,hP,hp i,min_eq_right hi.le,hn]
  have hji : p j ≠ i := fun h => hj' (by rw [← h,hp j])
  have hjp : p j ≠ p i := hp.injective.ne hj
  have hm : min j (p j) ≠ i := by rcases le_total j (p j) with h|h
                                  · rwa [min_eq_left h]
                                  rwa [min_eq_right h]
  have he : patch p P l j ≠ i := by unfold patch; split <;> assumption
  have he' : patch p P l j ≠ p i := by unfold patch; split <;> assumption
  rw [Function.comp_apply]
  have ht : patch p P (i::l) j = patch p P l j := by simp [patch,hm]
  rw [ht]
  split
  · exact (Equiv.swap_apply_of_ne_of_ne he he').symm
  rfl

variable [Fintype W] [DecidableEq W]

theorem orbit_moves (hp : Function.Involutive p) (hP : ∀ j, P (p j) ↔ P j)
    (c : Fin n → Code W) (state : (Fin n → Bits I) → Bits W)
    (h : ∀ i, i < p i → ∀ x, Moves (c i) (state x)
      (state (x ∘ (if P i then ⇑(Equiv.swap i (p i)) else id))))
    (x : Fin n → Bits I) : Moves (sequential c (orbits p)) (state x) (state (x ∘ mask p P)) := by
  rw [← patch_full p P hp]
  have hl : (orbits p).Nodup := (List.nodup_finRange _).filter _
  have he : ∀ i ∈ orbits p, i < p i := fun _ => (mem_orbits _ _).mp
  generalize orbits p = l at hl he ⊢
  induction l generalizing x with
  | nil =>
    have ht : patch p P [] = id := by funext i; simp [patch]
    rw [ht]
    exact Moves.nil _
  | cons i l ih =>
    have hi := he i List.mem_cons_self
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
    rw [patch_cons hp hP hi hn,sequential,List.flatMap_cons]
    exact (h i hi x).append (ih _ hl (fun j hj => he j (List.mem_cons_of_mem _ hj)))

omit [Fintype W] [DecidableEq W] in
theorem orbit_length (p : Fin n → Fin n) (c : Fin n → Code W) {d : ℕ}
    (h : ∀ i, (c i).length ≤ d) : (sequential c (orbits p)).length ≤ n*d := by
  refine (flatMap_cost c h _).trans (Nat.mul_le_mul_right _ ?_)
  simpa [orbits] using List.length_filter_le (fun i : Fin n => decide (i < p i)) (List.finRange n)

end CoulombDynamics.Workspace.Routing
