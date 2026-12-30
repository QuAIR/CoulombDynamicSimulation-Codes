module

public import CoulombDynamics.Leaf.Picks

/-!
# The cache lookup equals the picked physical row

A cache position without a valid row has neither a classical
source nor an electronic record. A hit uses the side bit of
that position to select the decoded slot.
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


variable {n : ℕ} {σ V : Type} (C : Catalog (Label n σ) V)
  (e : Fin W ↪ V) (i : Position q)

theorem item_focus (r : Request w q) :
    Payload.item (r.focus C e) i =
      if h : i.1.val < ((r.selected W).map e).card then
        C.decode (rosterOrder e (r.selected W) ⟨i.1.val,h⟩).val i.2 else none := by
  have hs : (r.focus C e).Serial := Lookup.serial _ _ _ (r.selected_le _)
  have he : (r.focus C e).selected i ↔ (r.focus C e).valid i :=
    ⟨And.left,fun h => ⟨h,hs.mem h⟩⟩
  let z : Option (Label n σ) := if h : i.1.val < ((r.selected W).map e).card then
    C.decode (rosterOrder e (r.selected W) ⟨i.1.val,h⟩).val i.2 else none
  rw [Payload.item,if_congr he rfl rfl]
  change @ite (Option (Label n σ)) (z.isSome = true) (Classical.propDecidable _) (some (z.getD C.fallback)) none = z
  cases z <;> simp

theorem item_hit (h : r.Picks W i.1.val k) :
    Payload.item (r.focus C e) i = C.decode (e ⟨k,h.lt⟩) i.2 := by
  have hi : i.1.val < ((r.selected W).map e).card := by
    rw [Finset.card_map,selected_card _ h.valid]
    exact h.small
  rw [item_focus,dite_eq_left hi,h.roster e hi]

theorem item_miss (h : ¬∃ k, r.Picks W i.1.val k) :
    Payload.item (r.focus C e) i = none := by
  rw [item_focus]
  apply dite_eq_right
  rw [Finset.card_map]
  by_cases he : r.Valid W
  · rw [selected_card _ he]
    exact fun hi => h ⟨_,Picks.of_valid he hi⟩
  · simp [selected,he]

end Request
end CoulombDynamics.Leaf
