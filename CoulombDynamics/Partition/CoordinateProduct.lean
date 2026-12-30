module

public import CoulombDynamics.Partition.Factorization

/-!
# Matrix elements of a product on disjoint coordinates

For a fixed pair of configurations exactly one intermediate assignment
can contribute between any two complementary parts. The statement is
entrywise and applies also to empty coordinate fibers.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Coordinates

open Matrix
open scoped Classical

variable {I J A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
  (label : I → J) (f : J → (I → A) → (I → A) → ℂ)
  (X : J → Matrix (I → A) (I → A) ℂ)

def Local : Prop := ∀ j x u y v, (∀ i, label i = j → x i = u i) →
    (∀ i, label i = j → y i = v i) → f j x y = f j u v

def entrywise : Prop := ∀ j x y,
  X j x y = if ∀ i, label i ≠ j → x i = y i then f j x y else 0

omit [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] in
theorem unique (j : J) (l : List J) (h : j ∉ l) (x z y : I → A)
    (ha : ∀ i, label i ≠ j → x i = z i) (hb : ∀ i, label i ∉ l → z i = y i) :
    z = fun i => if label i = j then y i else x i := by
  funext i
  split
  · rename_i hi
    exact hb i (hi ▸ h)
  · exact (ha i ‹_›).symm

theorem prod_entries (hf : Local label f) (hx : entrywise label f X)
    (l : List J) (hn : l.Nodup) (x y : I → A) :
    (l.map X).prod x y =
      if ∀ i, label i ∉ l → x i = y i then (l.map (fun j => f j x y)).prod else 0 := by
  induction l generalizing x with
  | nil =>
    simp [Matrix.one_apply, funext_iff]
  | cons j l ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hn
    let z := fun i => if label i = j then y i else x i
    have ha : ∀ i, label i ≠ j → x i = z i := fun i hi => (ite_eq_right hi).symm
    have hb : (∀ i, label i ∉ l → z i = y i) ↔ (∀ i, label i ∉ j :: l → x i = y i) := by
      constructor
      · intro h i hi
        have hm : label i ≠ j ∧ label i ∉ l := by simpa using hi
        exact (ha i hm.1).trans (h i hm.2)
      · intro h i hi
        by_cases he : label i = j
        · exact ite_eq_left he
        exact (ha i he).symm.trans (h i (by simp [he,hi]))
    have hm : l.map (fun u => f u z y) = l.map (fun u => f u x y) := by
      refine List.map_congr_left fun u hu => hf u z x y y (fun i hi => ?_) (fun _ _ => rfl)
      exact (ha i (by intro he; exact hj ((hi.symm.trans he) ▸ hu))).symm
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [hx, ite_eq_left ha, ih hn z, hm, List.map_cons, List.prod_cons,
        hf j x x z y (fun _ _ => rfl) (fun _ hi => ite_eq_left hi)]
      simp only [hb]
      split <;> simp
    · intro u _ hne
      rw [hx, ih hn u]
      split
      · rename_i h1
        split
        · rename_i h2
          exact False.elim (hne (unique label _ _ hj _ _ _ h1 h2))
        · exact mul_zero _
      · exact zero_mul _
    · simp

theorem full_product [Fintype J] (hf : Local label f) (hx : entrywise label f X)
    (x y : I → A) :
    (Finset.univ.toList.map X).prod x y =
      (Finset.univ.toList.map (fun j => f j x y)).prod := by
  rw [prod_entries label f X hf hx _ (Finset.nodup_toList _) x y, ite_eq_left (by simp)]

end CoulombDynamics.Partition.Coordinates
