module

public import CoulombDynamics.Workspace.Routing.PairCount

/-!
# Stable layouts for arrays of arbitrary length

The first load positions hold precisely the selected rows. Within each
of the two runs the original increasing order is preserved. A layout is
a permutation from new addresses to original addresses.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution

variable {n u m : ℕ} {X : Type} [Fintype X] [DecidableEq X]

def splitAt (hu : u ≤ n) : (Fin u ⊕ Fin (n-u)) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hu))

def firstAt (hu : u ≤ n) (i : Fin u) := splitAt hu (.inl i)
def lastAt (hu : u ≤ n) (i : Fin (n-u)) := splitAt hu (.inr i)

@[simp] theorem firstAt_val (hu : u ≤ n) (i : Fin u) : (firstAt hu i).val = i.val := rfl
@[simp] theorem lastAt_val (hu : u ≤ n) (i : Fin (n-u)) : (lastAt hu i).val = u+i.val := rfl

theorem split_cases (hu : u ≤ n) {P : Fin n → Prop}
    (h₁ : ∀ i, P (firstAt hu i)) (h₂ : ∀ i, P (lastAt hu i)) (j : Fin n) : P j := by
  obtain ⟨i|i,rfl⟩ := (splitAt hu).surjective j
  · exact h₁ i
  exact h₂ i

def stitch (hu : u ≤ n) (p : Equiv.Perm (Fin u)) (q : Equiv.Perm (Fin (n-u))) :
    Equiv.Perm (Fin n) :=
  (splitAt hu).symm.trans ((Equiv.sumCongr p q).trans (splitAt hu))

@[simp] theorem stitch_first (hu : u ≤ n) (p : Equiv.Perm (Fin u)) (q : Equiv.Perm (Fin (n-u)))
    (i : Fin u) : stitch hu p q (firstAt hu i) = firstAt hu (p i) := by
  simp [stitch,firstAt]

@[simp] theorem stitch_last (hu : u ≤ n) (p : Equiv.Perm (Fin u)) (q : Equiv.Perm (Fin (n-u)))
    (i : Fin (n-u)) : stitch hu p q (lastAt hu i) = lastAt hu (q i) := by
  simp [stitch,lastAt]

variable (s : Fin n → Guard X m) (z : Bits X)

theorem load_split (hu : u ≤ n) :
    loadOf s z = loadOf (s ∘ firstAt hu) z + loadOf (s ∘ lastAt hu) z := by
  unfold loadOf
  rw [← Equiv.sum_comp (splitAt hu) (weight s z), Fintype.sum_sum_type]
  rfl

structure Stable (p : Equiv.Perm (Fin n)) : Prop where
  selected (i : Fin n) : (s (p i)).bit z = 1 ↔ i.val < loadOf s z
  ordered {i j : Fin n} : i < j → (i.val < loadOf s z ↔ j.val < loadOf s z) → p i < p j

theorem stable_small (hn : n ≤ 1) : Stable s z (Equiv.refl _) where
  selected i := by
    have hh : (Finset.univ : Finset (Fin n)) = {i} := by
      ext j; simp; omega
    rw [loadOf,hh,Finset.sum_singleton,weight,Equiv.refl_apply,Fin.ext_iff,Fin.val_one]
    omega
  ordered _ _ := by assumption

variable {s z} {hu : u ≤ n} {p : Equiv.Perm (Fin u)} {q : Equiv.Perm (Fin (n-u))}

theorem stable_middle (hp : Stable (s ∘ firstAt hu) z p)
    (hq : Stable (s ∘ lastAt hu) z q) :
    Stable s z ((middle (loadOf (s ∘ firstAt hu) z) u (loadOf (s ∘ lastAt hu) z)).trans
      (stitch hu p q)) := by
  let a := loadOf (s ∘ firstAt hu) z
  let b := loadOf (s ∘ lastAt hu) z
  have ha : a ≤ u := by simpa only [Fintype.card_fin] using loadOf_le (s ∘ firstAt hu) z
  have hb : u+b ≤ n := by
    have h : b ≤ n-u := by simpa only [Fintype.card_fin] using loadOf_le (s ∘ lastAt hu) z
    omega
  let r := stitch hu p q
  have hm (i : Fin n) : (s (r i)).bit z = 1 ↔ rawActive a u b i := by
    induction i using split_cases hu with
    | h₁ i =>
      rw [show r (firstAt hu i) = _ from stitch_first ..,rawActive,firstAt_val,ite_eq_left i.isLt]
      exact hp.selected i
    | h₂ i =>
      rw [show r (lastAt hu i) = _ from stitch_last ..,rawActive,lastAt_val,ite_eq_right (by omega)]
      rw [Nat.add_lt_add_iff_left]
      exact hq.selected i
  have ho : ∀ i j : Fin n, i < j → (rawActive a u b i ↔ rawActive a u b j) → r i < r j := by
    intro i j
    unfold r rawActive
    induction i using split_cases hu <;> induction j using split_cases hu
    · rename_i i j
      rw [firstAt_val,firstAt_val,ite_eq_left i.isLt,ite_eq_left j.isLt,
        stitch_first,stitch_first]
      exact fun h he => hp.ordered h he
    · simp only [stitch_first,stitch_last,Fin.lt_def,firstAt_val,lastAt_val]
      omega
    · simp only [Fin.lt_def,firstAt_val,lastAt_val]
      omega
    rename_i i j
    simp only [stitch_last,Fin.lt_def,lastAt_val,not_lt_of_ge (Nat.le_add_right _ _),
      ite_false,Nat.add_lt_add_iff_left]
    exact fun h he => hq.ordered h he
  have hl : loadOf s z = a+b := load_split s z hu
  constructor
  · intro i
    rw [hl]
    exact (hm _).trans (middle_active ha hb i)
  intro i j hij he
  rw [hl] at he
  exact ho _ _ (middle_lt ha hb hij he)
    ((middle_active ha hb _).trans (he.trans (middle_active ha hb _).symm))

end CoulombDynamics.Workspace.Routing
