module

public import CoulombDynamics.Leaf.Engine

/-!
# Selecting a row of the active roster

A request supplies a partial injection from cache positions
into active rows. Invalid requests have empty domain, so even
unsorted and repeated indices present no routing conflicts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open Slots
namespace Request
variable {q w W j k : ℕ} {r : Request w q}


structure Picks (r : Request w q) (W j k : ℕ) : Prop where
  valid : r.Valid W
  small : j < r.size
  eq : r.index W j = k

namespace Picks

theorem of_valid (h : r.Valid W) (hj : j < r.size) : r.Picks W j (r.index W j) :=
  ⟨h,hj,rfl⟩

theorem index (h : r.Picks W j k) :
    (r.rows h.valid.pos ⟨j,h.small⟩).val = k :=
  (r.row_val _ _).trans h.eq

theorem lt (h : r.Picks W j k) : k < W := h.index ▸ (r.rows h.valid.pos ⟨j,h.small⟩).isLt

theorem pos (h : r.Picks W j k) : j < q+1 := h.small.trans_le r.size_le

theorem unique {l : ℕ} (h : r.Picks W j k) (g : r.Picks W j l) : k = l :=
  h.eq.symm.trans g.eq

theorem injective {l : ℕ} (h : r.Picks W j k) (g : r.Picks W l k) : j = l := by
  rcases lt_trichotomy j l with h₁|h₁|h₁
  · exact False.elim ((h.valid.sorted j l h₁ g.small).ne (h.eq.trans g.eq.symm))
  · exact h₁
  · exact False.elim ((h.valid.sorted l j h₁ h.small).ne (g.eq.trans h.eq.symm))

theorem selected (h : r.Picks W j k) : (⟨k,h.lt⟩ : Fin W) ∈ r.selected W := by
  rw [selected_eq _ h.valid]
  exact (show (r.rows h.valid.pos ⟨j,h.small⟩) = ⟨k,h.lt⟩ from Fin.ext h.index) ▸
    h.valid.row_mem _

theorem exists_iff {i : Fin W} :
    (∃ j, j < q+1 ∧ r.Picks W j i.val) ↔ i ∈ r.selected W := by
  constructor
  · rintro ⟨j,_,hj⟩
    exact hj.selected
  · intro hi
    unfold Request.selected at hi
    split at hi
    next hv =>
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨j.val,j.isLt.trans_le r.size_le,hv,j.isLt,(r.row_val _ _).symm⟩
    · simp at hi

theorem roster {V : Type*} (h : r.Picks W j k) (e : Fin W ↪ V)
    (hj : j < ((r.selected W).map e).card) :
    (rosterOrder e (r.selected W) ⟨j,hj⟩).val = e ⟨k,h.lt⟩ := by
  have he (s : Finset (Fin W)) (hs : s = h.valid.picked)
      (hj : j < (s.map e).card) : (rosterOrder e s ⟨j,hj⟩).val = e ⟨k,h.lt⟩ := by
    subst s
    exact (h.valid.roster e ⟨j,h.small⟩).trans (congrArg e (Fin.ext h.index))
  exact he _ (selected_eq _ h.valid) hj

end Picks

end Request
end CoulombDynamics.Leaf
