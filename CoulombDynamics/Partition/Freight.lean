module

public import CoulombDynamics.Partition.Parcel

/-!
# Stable links for the payload exchange

The source link uses the increasing order of a color fiber. The target
link is the row of that ordered element in the corresponding child.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Split

open Execution ColorWord
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N Q P w S R W : ℕ} {J V σ : Type} [Fintype J] {ξ T : ℝ}
  {A : Layout N S J V} (F : Split A Q R)

abbrev Freight := Σ j : F.Next, Fin (F.span j).count

def fromParcel (i : F.Freight) : Fin S :=
  A.cells.atRow i.1.1.val (Fin.castLE (A.fits _)
    (Bucket.order (F.color i.1.1.val) i.1.2 i.2))

theorem fromParcel_inj : Function.Injective F.fromParcel := by
  rintro ⟨⟨⟨j,hj⟩,c⟩,u⟩ ⟨⟨⟨k,hk⟩,d⟩,v⟩ h
  have he : (⟨j,Fin.castLE (A.fits j) (Bucket.order (F.color j) c u)⟩ :
      Σ j, Fin (A.len j)) = ⟨k,Fin.castLE (A.fits k) (Bucket.order (F.color k) d v)⟩ :=
    A.cells.index.injective h
  have h₁ : j = k := congrArg Sigma.fst he
  subst k
  have h₂ : Bucket.order (F.color j) c u = Bucket.order (F.color j) d v :=
    Fin.ext (congrArg (fun z => z.2.val) he)
  have h₃ : c = d := (Bucket.color _ _ u).symm.trans
    ((congrArg (F.color j) h₂).trans (Bucket.color _ _ v))
  subst d
  have h₄ : u = v := (Bucket.order (F.color j) c).injective h₂
  subst v
  rfl

def ship : F.Freight ↪ Fin S := ⟨F.fromParcel,F.fromParcel_inj⟩

theorem ship_used (j : J) (hj : F.run j) (i : Fin (A.span j).count) :
    A.cells.atRow j (Fin.castLE (A.fits j) i) ∈ Set.range F.ship := by
  obtain ⟨q,hq⟩ := Bucket.exists_index (F.color j) _ (rfl : F.color j i = _)
  refine ⟨⟨⟨⟨j,hj⟩,F.color j i⟩,q⟩,?_⟩
  change A.cells.atRow j (Fin.castLE (A.fits j) (Bucket.order _ _ q)) = _
  rw [hq]

variable {D : System n m g N w σ V} (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (ha : A.Valid D Q P W ξ T)

def receive : F.Freight ↪ Fin R where
  toFun i := (F.child hQ hξ ha).cells.atRow i.1
    (Fin.castLE ((F.child hQ hξ ha).fits _) i.2)
  inj' := by
    rintro ⟨j,u⟩ ⟨k,v⟩ h
    have he : (⟨j,Fin.castLE ((F.child hQ hξ ha).fits j) u⟩ :
        Σ j, Fin ((F.span j).slots N)) =
        ⟨k,Fin.castLE ((F.child hQ hξ ha).fits k) v⟩ := (F.blocks hQ).index.injective h
    have h₁ : j = k := congrArg Sigma.fst he
    subst k
    exact congrArg (Sigma.mk j) (Fin.ext (congrArg (fun z => z.2.val) he))

def parcelCode (j : J) (q : Fin (A.len j)) : ℕ :=
  if F.run j then
    if h : q.val < (A.span j).count then
      let u : Fin (A.span j).count := ⟨q.val,h⟩
      let b := F.color j u
      F.base j + b.val * (A.len j / F.fan j) + Bucket.preceding (F.color j) b u + 1
    else 0
  else 0

def parcelCodes := A.cells.tabulate 0 F.parcelCode

theorem parcelCodes_ship (i : F.Freight) :
    F.parcelCodes (F.ship i) = (F.receive hQ hξ ha i).val + 1 := by
  obtain ⟨⟨j,c⟩,u⟩ := i
  change F.parcelCodes (A.cells.atRow j.val (Fin.castLE (A.fits j.val)
    (Bucket.order (F.color j.val) c u))) = _
  erw [parcelCodes,A.cells.tabulate_row,parcelCode,ite_eq_left j.property,
    dite_eq_left (Bucket.order (F.color j.val) c u).isLt]
  change F.base j.val + (F.color j.val (Bucket.order (F.color j.val) c u)).val *
    (A.len j.val / F.fan j.val) + Bucket.preceding (F.color j.val)
    (F.color j.val (Bucket.order (F.color j.val) c u)) (Bucket.order (F.color j.val) c u) + 1 = _
  erw [Bucket.color (F.color j.val) c u,Bucket.preceding_order (F.color j.val) c u]
  rfl

end CoulombDynamics.Partition.Window.Split
