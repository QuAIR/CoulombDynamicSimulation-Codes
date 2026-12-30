module

public import CoulombDynamics.Partition.Freight

/-!
# A payload arriving in a child has the exact requested bit representation
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N Q P w S R W b : ℕ} {J V σ : Type} {ξ T : ℝ}

namespace System

variable [NeZero b] (D : System n m g N w σ V) (p : Span V)
  (c : Fin p.count → ZMod b) (j : ZMod b) (x : D.Data p)

theorem payload_bucket (u : Fin (Load.count c j)) (s : Bool) :
    let code := D.decode ((p.bucket c j).e u) s
    payload D.pack (p.bucket c j).e (D.project p c j x) code = payload D.pack p.e x code := by
  dsimp only
  cases he : D.decode ((p.bucket c j).e u) s with
  | none => rfl
  | some v =>
    rcases v with i|a
    · have hm := D.pack_decode _ _ _ he
      have h₁ : D.active (p.bucket c j) i := ⟨u,hm.symm⟩
      have h₂ : D.active p i := ⟨Bucket.order c j u,hm.symm⟩
      rw [payload,payload,dite_eq_left h₁,dite_eq_left h₂]
      rfl
    rfl

theorem parcel_bucket (u : Fin (Load.count c j)) :
    occupied D.pack D.decode (p.bucket c j).e D.address D.src 1 ((p.bucket c j).slots N)
      (p.bucket c j).den (D.project p c j x) u ∘ parcel =
    occupied D.pack D.decode p.e D.address D.src 1 (p.slots N) p.den x
      (Bucket.order c j u) ∘ parcel := by
  funext i
  rcases i with k|⟨s,k|k⟩
  · rfl
  · rfl
  exact congrFun (D.payload_bucket p c j x u s) k

end System

namespace Split

variable [Fintype J] {A : Layout N S J V} (F : Split A Q R)
  {D : System n m g N w σ V} (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (ha : A.Valid D Q P W ξ T)

theorem parcels_link (x : A.States D) (i : F.Freight) :
    (F.child hQ hξ ha).parcels D (F.restrict D x) (F.receive hQ hξ ha i) =
      A.parcels D x (F.ship i) := by
  change (F.child hQ hξ ha).parcels D (F.restrict D x) ((F.child hQ hξ ha).cells.atRow i.1
    (Fin.castLE ((F.child hQ hξ ha).fits i.1) i.2)) =
    A.parcels D x (A.cells.atRow i.1.1.val
      (Fin.castLE (A.fits i.1.1.val) (Bucket.order (F.color i.1.1.val) i.1.2 i.2)))
  erw [Layout.parcels_body,Layout.parcels_body]
  exact D.parcel_bucket _ _ _ _ _

theorem receive_empty (x : A.States D) (i : Fin R) (hi : i ∉ Set.range (F.receive hQ hξ ha)) :
    (F.child hQ hξ ha).parcels D (F.restrict D x) i = 0 := by
  rcases (F.child hQ hξ ha).cells.cases_row i with hg|⟨j,q,rfl⟩
  · exact Layout.parcels_gap _ _ _ hg
  refine Layout.parcels_empty _ _ _ _ _ ?_
  intro hq
  exact hi ⟨⟨j,⟨q.val,hq⟩⟩,rfl⟩

end Split

end CoulombDynamics.Partition.Window
