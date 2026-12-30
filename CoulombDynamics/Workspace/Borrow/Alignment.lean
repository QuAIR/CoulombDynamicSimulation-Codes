module

public import CoulombDynamics.Workspace.Borrow.Placement

/-!
# Agreement of the physical and streamed electronic orders

Every paired entry of the streamed table has the same row number as
the corresponding record after the physical stable partition.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Partition
open scoped Classical

variable {σ X : Type} {n S W m : ℕ}

def Aligned (e : Fin W ↪ Packed n σ) (π : Equiv.Perm (Fin (n/2))) : Prop :=
  ∀ j i, e j = packedPairs n σ i → (π.symm i).val = j.val

theorem aligned_catalog [Fintype X] [DecidableEq X] [Fintype σ] (order : σ ≃ Fin (Fintype.card σ))
    (s : Packed n σ → Routing.Guard X m) (z : Bits X) {π : Equiv.Perm (Fin (n/2))}
    (h : Routing.Stable (s ∘ packedPairs n σ) z π) :
    Aligned ((catalog n order).entry s z) π := by
  intro j i hj
  have hi : (s (packedPairs n σ (π (π.symm i)))).bit z = 1 := by
    rw [π.apply_symm_apply,← hj,← Directory.entry_range (catalog n order)]
    exact ⟨j,rfl⟩
  obtain ⟨k,hk,hk'⟩ := (catalog n order).entry_first s _ (catalog_pairs n order) z h _ hi
  rw [π.apply_symm_apply] at hk'
  have hkj := ((catalog n order).entry s z).injective (hk'.trans hj.symm)
  exact hk.symm.trans (congrArg Fin.val hkj)

abbrev Active (e : Fin W ↪ Packed n σ) := Window.I (consecutive n σ).label e

def sendTo (e : Fin W ↪ Packed n σ) (hS : W ≤ S) :=
  (consecutive n σ).place e hS

def fromFront (e : Fin W ↪ Packed n σ) (hS : W ≤ S) (k : Active e) : FrontRows n S :=
  if _ : k.val.val/2 < n/2 then .inl (sendTo e hS k)
  else .inr ⟨0,by have := k.val.isLt; omega⟩

def permFront (hu : S ≤ n/2) (π : Equiv.Perm (Fin (n/2))) : FrontRows n S ↪ Fin n :=
  (frontRows hu).trans (liftPairs (completePairs n) π).toEmbedding

variable {e : Fin W ↪ Packed n σ} {π : Equiv.Perm (Fin (n/2))}
    (h : Aligned e π) (hS : W ≤ S) (hu : S ≤ n/2)

namespace Aligned

include h in
theorem origin (k : Active e) : permFront hu π (fromFront e hS k) = k.val := by
  obtain ⟨j,hj⟩ := k.property
  let b := (consecutive n σ).side (.inl k.val)
  have he : sendTo e hS k = (Fin.castLE hS j,b) :=
    ((consecutive n σ).place_iff e hS _ j b).mpr
      (((consecutive n σ).decode_iff _ _ _).mpr ⟨hj.symm,rfl⟩)
  unfold fromFront
  split
  · rename_i hk
    let i : Fin (n/2) := ⟨k.val.val/2,hk⟩
    have hi : (π.symm i).val = j.val := h j i hj
    have hp : π (Fin.castLE hu (Fin.castLE hS j)) = i :=
      π.eq_symm_apply.mp (Fin.ext hi.symm)
    rw [he]
    change liftPairs (completePairs n) π (completePairs n (Fin.castLE hu (Fin.castLE hS j),b)) = _
    rw [liftPairs_at,hp]
    apply Fin.ext
    simp [completePairs,pairs,i,b,consecutive]
    by_cases h : k.val.val % 2 = 1 <;> simp [h] <;> omega
  rename_i hk
  let j₀ : Fin (n%2) := ⟨0,by omega⟩
  change liftPairs (completePairs n) π (⟨2*(n/2)+j₀.val,by omega⟩ : Fin n) = _
  rw [liftPairs_off _ _ (singleton_out j₀)]
  apply Fin.ext
  simp only [j₀]
  omega

def take (h : Aligned e π) (hS : W ≤ S) (hu : S ≤ n/2) : Active e ↪ FrontRows n S where
  toFun := fromFront e hS
  inj' := by
    intro k l he
    apply Subtype.ext
    rw [← h.origin hS hu k,← h.origin hS hu l,he]

theorem take_trans :
    (h.take hS hu).trans (permFront hu π) = Function.Embedding.subtype _ :=
  Function.Embedding.ext (fun k => h.origin hS hu k)

end Aligned
end CoulombDynamics.Workspace.Borrow
