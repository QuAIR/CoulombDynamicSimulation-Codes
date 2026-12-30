module

public import CoulombDynamics.Partition.Capacity
public import Mathlib.Data.Fintype.BigOperators

/-!
# Reindexing a batch by a finite family

Collecting every component in any fixed enumeration is a bijection, even for an
empty family. The five operators reduce to finite products and the load to a sum.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Item

open Finset
open scoped Matrix Kronecker Classical

variable {J : Type} (g : J → Item)

def localBatch (a : ℝ) (i : Item) := Batch.single i.W i.E i.U a i.width

def packData : (l : List J) → (∀ j, (g j).data) → Data (l.map g)
  | [], _ => ()
  | j :: l, x => (x j, packData l x)

theorem packData_inj {x y : ∀ j, (g j).data} (l : List J)
    (h : packData g l x = packData g l y) (k : J) (hk : k ∈ l) : x k = y k := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    have ht : (x j, packData g l x) = (y j, packData g l y) := h
    rcases List.mem_cons.mp hk with rfl|hl
    · exact congrArg Prod.fst ht
    · exact ih (congrArg Prod.snd ht) hl

theorem cardData (l : List J) :
    Fintype.card (Data (l.map g)) =
      (l.map fun j => Fintype.card (g j).data).prod := by
  induction l with
  | nil => exact Fintype.card_unit
  | cons j l ih =>
    change Fintype.card ((g j).data × Data (l.map g)) = _
    rw [Fintype.card_prod, ih, List.map_cons, List.prod_cons]

def listData [Fintype J] : (∀ j, (g j).data) ≃ Data (univ.toList.map g) :=
  Equiv.ofBijective (packData g _) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h => funext fun k => packData_inj g _ h k (by simp),
      by rw [Fintype.card_pi,cardData,prod_map_toList]⟩)

def packJoint : (l : List J) → (∀ j, ((g j).signal × Fin 4)) → Joint (l.map g)
  | [], _ => ()
  | j :: l, x => (x j, packJoint l x)

theorem packJoint_inj {x y : ∀ j, ((g j).signal × Fin 4)} (l : List J)
    (h : packJoint g l x = packJoint g l y) (k : J) (hk : k ∈ l) : x k = y k := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    have ht : (x j, packJoint g l x) = (y j, packJoint g l y) := h
    rcases List.mem_cons.mp hk with rfl|hl
    · exact congrArg Prod.fst ht
    · exact ih (congrArg Prod.snd ht) hl

theorem cardJoint (l : List J) :
    Fintype.card (Joint (l.map g)) =
      (l.map fun j => Fintype.card ((g j).signal × Fin 4)).prod := by
  induction l with
  | nil => exact Fintype.card_unit
  | cons j l ih =>
    change Fintype.card (((g j).signal × Fin 4) × Joint (l.map g)) = _
    rw [Fintype.card_prod, ih, List.map_cons, List.prod_cons]

def listJoint [Fintype J] : (∀ j, ((g j).signal × Fin 4)) ≃ Joint (univ.toList.map g) :=
  Equiv.ofBijective (packJoint g _) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h => funext fun k => packJoint_inj g _ h k (by simp),
      by rw [Fintype.card_pi,cardJoint,prod_map_toList]⟩)

variable [Fintype J] (a : ℝ)

theorem list_input (x : ∀ j, (g j).signal × Fin 4) (y : ∀ j, (g j).data) :
    (assemble a (univ.toList.map g)).input (listJoint g x) (listData g y) =
      ∏ j, (localBatch a (g j)).input (x j) (y j) := by
  rw [← prod_map_toList]
  change (assemble a (univ.toList.map g)).input (packJoint g _ x) (packData g _ y) = _
  induction (univ : Finset J).toList with
  | nil => exact Matrix.one_apply_eq (α := ℂ) ()
  | cons j l ih =>
    conv_rhs => rw [List.map_cons,List.prod_cons,← ih]
    rfl

theorem list_target (x : ∀ j, (g j).signal × Fin 4) (y : ∀ j, (g j).data) :
    (assemble a (univ.toList.map g)).target (listJoint g x) (listData g y) =
      ∏ j, (localBatch a (g j)).target (x j) (y j) := by
  rw [← prod_map_toList]
  change (assemble a (univ.toList.map g)).target (packJoint g _ x) (packData g _ y) = _
  induction (univ : Finset J).toList with
  | nil => exact Matrix.one_apply_eq (α := ℂ) ()
  | cons j l ih =>
    conv_rhs => rw [List.map_cons,List.prod_cons,← ih]
    rfl

theorem list_call (x : ∀ j, (g j).signal × Fin 4) (y : ∀ j, (g j).signal × Fin 4) :
    (assemble a (univ.toList.map g)).call (listJoint g x) (listJoint g y) =
      ∏ j, (localBatch a (g j)).call (x j) (y j) := by
  rw [← prod_map_toList]
  change (assemble a (univ.toList.map g)).call (packJoint g _ x) (packJoint g _ y) = _
  induction (univ : Finset J).toList with
  | nil => exact Matrix.one_apply_eq (α := ℂ) ()
  | cons j l ih =>
    conv_rhs => rw [List.map_cons,List.prod_cons,← ih]
    rfl

theorem list_afterFirst (x : ∀ j, (g j).signal × Fin 4) (y : ∀ j, (g j).signal × Fin 4) :
    (assemble a (univ.toList.map g)).afterFirst (listJoint g x) (listJoint g y) =
      ∏ j, (localBatch a (g j)).afterFirst (x j) (y j) := by
  rw [← prod_map_toList]
  change (assemble a (univ.toList.map g)).afterFirst (packJoint g _ x) (packJoint g _ y) = _
  induction (univ : Finset J).toList with
  | nil => exact Matrix.one_apply_eq (α := ℂ) ()
  | cons j l ih =>
    conv_rhs => rw [List.map_cons,List.prod_cons,← ih]
    rfl

theorem list_beforeThird (x : ∀ j, (g j).signal × Fin 4) (y : ∀ j, (g j).signal × Fin 4) :
    (assemble a (univ.toList.map g)).beforeThird (listJoint g x) (listJoint g y) =
      ∏ j, (localBatch a (g j)).beforeThird (x j) (y j) := by
  rw [← prod_map_toList]
  change (assemble a (univ.toList.map g)).beforeThird (packJoint g _ x) (packJoint g _ y) = _
  induction (univ : Finset J).toList with
  | nil => exact Matrix.one_apply_eq (α := ℂ) ()
  | cons j l ih =>
    conv_rhs => rw [List.map_cons,List.prod_cons,← ih]
    rfl

theorem list_load (x : ∀ j, (g j).signal × Fin 4) :
    (assemble a (univ.toList.map g)).load (listJoint g x) =
      ∑ j, labelLoad (g j).width (x j) := by
  rw [← sum_map_toList]
  change (assemble a (univ.toList.map g)).load (packJoint g _ x) = _
  induction (univ : Finset J).toList with
  | nil => rfl
  | cons j l ih =>
    conv_rhs => rw [List.map_cons,List.sum_cons,← ih]
    rfl

end CoulombDynamics.Partition.Item
