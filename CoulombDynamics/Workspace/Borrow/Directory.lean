module

public import CoulombDynamics.Workspace.Borrow.Addresses
public import CoulombDynamics.Partition.Restore

/-!
# Original addresses of the compacted electron prefix

Packed labels are ordered by complete electron pairs first, then the
optional singleton and finally the sources. All selected complete pairs
have exactly the same rank in the in-place and streamed arrangements.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution
open CoulombDynamics.Frame (Label)
open CoulombDynamics.Partition
open scoped Classical

variable {V X σ : Type} {n N S u b m : ℕ} [Fintype X] [DecidableEq X]

namespace Directory

variable (a : Directory V N) (s : V → Routing.Guard X m)

theorem prefix_split (p : Fin u ↪ V) (hp : ∀ i, (a.key (p i)).val = i.val) (x : Bits X) :
    ∃ t, a.addresses s x = (selected (s ∘ p) x).map Fin.val ++ t := by
  let l := a.addresses s x
  have he : (l.filter fun i => decide (i < u)) = (selected (s ∘ p) x).map Fin.val := by
    refine ((a.sorted_addresses s x).filter _).eq_of_mem_iff
      ((selected_sorted _ _).map _ fun _ _ h => h) ?_
    intro i
    rw [List.mem_filter,List.mem_map,decide_eq_true_eq]
    constructor
    · rintro ⟨hi,hu⟩
      obtain ⟨v,hv,rfl⟩ := (a.address_iff s x i).mp hi
      let j : Fin u := ⟨(a.key v).val,hu⟩
      have hj : p j = v := a.key.injective (Fin.ext (hp j))
      exact ⟨j,by simp [hj,hv],rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨(a.address_iff s x _).mpr ⟨p j,(mem_selected _ _ _).mp hj,hp j⟩,j.isLt⟩
  refine ⟨l.filter fun i => decide (u ≤ i),?_⟩
  rw [← he]
  symm
  refine List.Pairwise.eq_of_mem_iff (r:=(· < · : ℕ → ℕ → Prop)) ?_ (a.sorted_addresses s x) ?_
  · rw [List.pairwise_append]
    refine ⟨(a.sorted_addresses s x).filter _,(a.sorted_addresses s x).filter _,?_⟩
    intro i hi j hj
    exact lt_of_lt_of_le (of_decide_eq_true (List.mem_filter.mp hi).2)
      (of_decide_eq_true (List.mem_filter.mp hj).2)
  intro i
  simp [l]
  grind

theorem entry_first (p : Fin u ↪ V) (hp : ∀ i, (a.key (p i)).val = i.val) (x : Bits X)
    {π : Equiv.Perm (Fin u)} (h : Routing.Stable (s ∘ p) x π) (i : Fin u)
    (hi : (s (p (π i))).bit x = 1) :
    ∃ j : Fin (a.addresses s x).length, j.val = i.val ∧ a.entry s x j = p (π i) := by
  obtain ⟨t,ht⟩ := a.prefix_split s p hp x
  have h₀ : i.val < Routing.loadOf (s ∘ p) x := (h.selected i).mp hi
  have h₁ : i.val < ((selected (s ∘ p) x).map Fin.val).length := by
    rwa [List.length_map,selected_length]
  have h₂ : i.val < (a.addresses s x).length := by rw [ht,List.length_append]; omega
  let j : Fin (a.addresses s x).length := ⟨i.val,h₂⟩
  refine ⟨j,rfl,a.key.injective (Fin.ext ?_)⟩
  rw [a.entry_key,hp]
  change (a.addresses s x)[i.val] = _
  simp only [ht,List.getElem_append_left h₁,List.getElem_map]
  simp [selected_stable h]

def span (x : Bits X) (b : ℕ) [NeZero b] : Window.Span V where
  count := (a.addresses s x).length
  den := b
  positive := NeZero.pos b
  e := a.entry s x

end Directory

abbrev Packed (n : ℕ) (σ : Type) := Label ((n+1)/2) σ

def packedPairs (n : ℕ) (σ : Type) : Fin (n/2) ↪ Packed n σ :=
  (Fin.castLEEmb (by omega)).trans Function.Embedding.inl

def catalog (n : ℕ) [Fintype σ] (order : σ ≃ Fin (Fintype.card σ)) : Directory (Packed n σ) (Fintype.card (Packed n σ)) :=
  ⟨((Equiv.sumCongr (Equiv.refl _) order).trans finSumFinEquiv).trans
    (finCongr (by simp [Packed,Frame.Label]))⟩

theorem catalog_pairs (n : ℕ) [Fintype σ] (order : σ ≃ Fin (Fintype.card σ)) (i : Fin (n/2)) :
    ((catalog n order).key (packedPairs n σ i)).val = i.val := rfl

end CoulombDynamics.Workspace.Borrow
