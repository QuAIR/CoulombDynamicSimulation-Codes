module

public import CoulombDynamics.Workspace.Borrow.RowTests

/-!
# Exact placement of all selected electronic data
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Partition
set_option synthInstance.maxSize 16384

variable {n W S w : ℕ} {σ : Type} [Fintype σ] {order : σ ≃ Fin (Fintype.card σ)}
  {e : Fin W ↪ Packed n σ} {π : Equiv.Perm (Fin (n/2))} {y : Bits (Guide S w)}

theorem electronic_key (order : σ ≃ Fin (Fintype.card σ)) (i : Fin n) :
    ((catalog n order).key ((consecutive n σ).label (.inl i))).val = i.val/2 := rfl

theorem selected_key (hS : W ≤ S) (j : Fin S) (hj : j.val < W) (b : Bool)
    (hl : 2*((catalog n order).key (e ⟨j.val,hj⟩)).val + b.toNat < n) :
    ∃ k : Active e, sendTo e hS k = (j,b) ∧
      k.val.val / 2 = ((catalog n order).key (e ⟨j.val,hj⟩)).val := by
  let t : Fin W := ⟨j.val,hj⟩
  let i : Fin n := ⟨_,hl⟩
  have hi : i.val/2 = ((catalog n order).key (e t)).val := by
    cases b <;> simp [i,t]; omega
  have he : e t = (consecutive n σ).label (.inl i) :=
    (catalog n order).key.injective (Fin.ext hi.symm)
  let k : Active e := ⟨i,⟨t,he⟩⟩
  refine ⟨k,((consecutive n σ).place_iff e hS k t b).mpr ?_,hi⟩
  refine ((consecutive n σ).decode_iff _ _ _).mpr ⟨he.symm,?_⟩
  change decide (i.val%2 = 1) = b
  cases b <;> simp [i]

theorem Indexed.graph (h : Indexed order e y) (hw : Fintype.card (Packed n σ) < 2^w)
    (ha : Aligned e π) (hS : W ≤ S) (hu : S ≤ n/2) :
    (placement n S).Graph (rowTest w) y (ha.take hS hu) (sendTo e hS) where
  enabled := by
    rintro (⟨i,b⟩|⟨i,a⟩) hg
    · obtain ⟨hi,hk⟩ := (h.pair hw i b).mp hg
      obtain ⟨k,hk',hk''⟩ := selected_key (e:=e) (order:=order) hS i hi b
        (by cases b <;> simp <;> omega)
      have hh : k.val.val/2 < n/2 := by omega
      exact ⟨k,by simp [placement,Aligned.take,fromFront,hh,hk'],hk'.symm⟩
    obtain ⟨hi,hk⟩ := (h.single hw i a).mp hg
    obtain ⟨k,hk',hk''⟩ := selected_key (e:=e) (order:=order) hS i hi false (by have := a.isLt; simp; omega)
    have hh : ¬k.val.val/2 < n/2 := by omega
    refine ⟨k,?_,hk'.symm⟩
    simp [placement,Aligned.take,fromFront,hh]
    omega
  present := by
    intro k
    obtain ⟨j,hj⟩ := k.property
    let b := (consecutive n σ).side (.inl k.val)
    have he : sendTo e hS k = (Fin.castLE hS j,b) :=
      ((consecutive n σ).place_iff e hS k j b).mpr
        (((consecutive n σ).decode_iff _ _ _).mpr ⟨hj.symm,rfl⟩)
    have ht : ((catalog n order).key (e j)).val = k.val.val/2 := by rw [hj,electronic_key]
    by_cases hk : k.val.val / 2 < n/2
    · refine ⟨.inl (Fin.castLE hS j,b), (h.pair hw _ _).mpr ⟨j.isLt,ht.trans_lt hk⟩,
        ?_,he.symm⟩
      simp [placement,Aligned.take,fromFront,hk,he]
    have hs : k.val.val/2 = n/2 := by omega
    have hb : b = false := by simp [b,consecutive]; omega
    rw [hb] at he
    refine ⟨.inr (Fin.castLE hS j,⟨0,by omega⟩),
      (h.single hw _ _).mpr ⟨j.isLt,ht.trans hs⟩,?_,he.symm⟩
    simp [placement,Aligned.take,fromFront,hk]

end CoulombDynamics.Workspace.Borrow
