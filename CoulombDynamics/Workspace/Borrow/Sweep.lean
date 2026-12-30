module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Choice

/-!
# Reducing exchange to a single bit flip

For each non-pivot coordinate with a set difference bit, add the pivot
bit into that coordinate. The additions are one Toffoli each. A final
wire swap moves the pivot to a fixed, designated location.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution

variable {w : ℕ}

abbrev Pair (w : ℕ) := Fin w ⊕ Fin w

def addPivot (i j : Fin w) : Code (Pair w) :=
  if h : j = i then [] else
    twoBit (.inl j) (.inl i) (.inr j) (by simpa using h) (by simp) (by simp) 1 1

def spread (i : Fin w) (x d : Word w) (j : Fin w) : Bit :=
  if j ≠ i ∧ x i = 1 ∧ d j = 1 then flipBit (x j) else x j

theorem addPivot_moves (i j : Fin w) (x d : Word w) :
    Moves (addPivot i j) (Sum.elim x d) (Sum.elim (Function.update x j (spread i x d j)) d) := by
  unfold addPivot
  split
  · subst j
    simp [spread]
  rename_i h
  convert twoBit_moves _ _ _ _ _ _ _ _ (Sum.elim x d) using 1
  rw [conditionalFlip]
  change _ = if x i = 1 ∧ d j = 1 then Function.update (Sum.elim x d) (.inl j) (flipBit (x j)) else _
  funext k
  rcases k with k|k
  · by_cases hk : k = j
    · subst k
      split <;> simp_all [spread]
    split <;> simp [hk]
  split <;> simp

theorem spread_update (i j : Fin w) (x d : Word w) (k : Fin w) (hk : k ≠ j) :
    spread i (Function.update x j (spread i x d j)) d k = spread i x d k := by
  by_cases hi : i = j
  · subst i
    simp [spread]
  simp [spread, hi, hk]

theorem sweepList_moves (i : Fin w) (x d : Word w) (l : List (Fin w)) (hl : l.Nodup) :
    Moves (l.flatMap (addPivot i)) (Sum.elim x d)
      (Sum.elim (fun j => if j ∈ l then spread i x d j else x j) d) := by
  induction l generalizing x with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons]
    have he := (addPivot_moves i j x d).append (ih _ hl)
    convert he using 1
    congr 1
    funext k
    by_cases hk : k = j
    · subst k
      simp [hj]
    simp [hk, spread_update _ _ _ _ _ hk]

def reduce (t i : Fin w) : Code (Pair w) :=
  (Address.entries _).flatMap (addPivot i) ++ Code.onWires Function.Embedding.inl (swapBits t i)

def reduced (t i : Fin w) (x d : Word w) : Word w :=
  spread i x d ∘ Equiv.swap t i

theorem reduce_moves (t i : Fin w) (x d : Word w) :
    Moves (reduce t i) (Sum.elim x d) (Sum.elim (reduced t i x d) d) := by
  have he := sweepList_moves i x d (Address.entries _) (Address.nodup _)
  simp only [Address.mem, ite_true] at he
  exact he.append ((swapBits_moves t i _).left d)

theorem reduce_length (t i : Fin w) : (reduce t i).length ≤ 5*w + 3 := by
  have h (j : Fin w) : (addPivot i j).length ≤ 5 := by unfold addPivot; split <;> simp
  have h₁ := flatMap_cost _ h (Address.entries _)
  simp only [Address.length, Fintype.card_fin] at h₁
  rw [reduce, List.length_append, Code.length_onWires]
  have := swapBits_length t i
  omega

theorem spread_else (i j : Fin w) (x d : Word w) (hi : d i = 1) (hj : j ≠ i) :
    spread i (x+d) d j = spread i x d j := by
  simp only [spread, Pi.add_apply, hi, ne_eq, hj]
  generalize x i = a
  generalize x j = b
  generalize d j = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

theorem reduced_flip (t i : Fin w) (x d : Word w) (hi : d i = 1) :
    reduced t i (x+d) d = Function.update (reduced t i x d) t (flipBit (reduced t i x d t)) := by
  funext j
  by_cases h : j = t
  · subst j
    simp [reduced, spread, hi, bit_flip_add]
  have hne : Equiv.swap t i j ≠ i := by
    exact fun he => (Equiv.swap t i).injective.ne h (he.trans (Equiv.swap_apply_left t i).symm)
  rw [Function.update_of_ne h]
  exact spread_else _ _ _ _ hi hne

end CoulombDynamics.Workspace.Borrow
