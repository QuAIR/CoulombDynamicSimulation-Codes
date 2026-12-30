module

public import CoulombDynamics.Leaf.Padding

/-!
# Matching transfers by canonical addresses

A legal lattice transfer and its negative give a partial involution on
data and slot addresses. Re-encoding rejects unused longitudinal parity,
noncanonical signs, ties and all duplicated slots.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

structure Transfer (ι α : Type*) where
  legal : ι → Lattice → Prop
  address : ∀ j, Addresses α (legal j)
  next : ι → Lattice → ι
  reverse : ∀ j v, legal j v → legal (next j v) (-v)
  retreat : ∀ j v, legal j v → next (next j v) (-v) = j

namespace Transfer

variable {ι α : Type*} (R : Transfer ι α)

def go (x : ι × α) : ι × α :=
  open Classical in
  let v := (R.address x.1).read x.2
  if hv : R.legal x.1 v then
    (R.next x.1 v, (R.address (R.next x.1 v)).pack (-v) (R.reverse _ _ hv))
  else x

theorem pack_congr {j k : ι} {v u : Lattice} {h : R.legal j v} {g : R.legal k u}
    (he : j = k) (hf : v = u) : (R.address j).pack v h = (R.address k).pack u g := by
  subst k u
  rfl

theorem go_pack (j : ι) (v : Lattice) (hv : R.legal j v) :
    R.go (j, (R.address j).pack v hv) =
      (R.next j v, (R.address (R.next j v)).pack (-v) (R.reverse _ _ hv)) := by
  simp [go, Addresses.read_pack, hv]
  exact R.pack_congr (congrArg (R.next j) ((R.address j).read_pack v hv)) rfl

theorem involutive (j : ι) (a : α) (h : (R.address j).Accepted a) :
    R.go (R.go (j,a)) = (j,a) := by
  obtain ⟨v,hv, rfl⟩ : ∃ v, ∃ hv : R.legal j v, a = (R.address j).pack v hv :=
    ⟨_, h.choose, h.choose_spec.symm⟩
  rw [go_pack, go_pack]
  simp only [R.retreat j v hv, neg_neg]
  exact Prod.ext rfl (R.pack_congr (R.retreat j v hv) rfl)

def path (f : ι → Lattice → ℂ) (hf : ∀ j v, R.legal j v → ‖f j v‖ ≤ 1) :
    Channel ι α where
  forward := R.go
  backward := R.go
  amp x := open Classical in
    if (R.address x.1).Accepted x.2 then f x.1 ((R.address x.1).read x.2) else 0
  inverse x hx := by
    split at hx
    next h => exact R.involutive _ _ h
    · contradiction
  bound x := by
    split
    next h => exact hf _ _ h.choose
    · simp


theorem raw_path [Fintype α] [DecidableEq ι]
    (f : ι → Lattice → ℂ) (hf : ∀ j v, R.legal j v → ‖f j v‖ ≤ 1)
    (s : Finset Lattice) (he : ∀ j v, R.legal j v → v ∈ s) (i j : ι) :
    (R.path f hf).raw i j =
      open Classical in ∑ v ∈ s, if R.legal j v ∧ R.next j v = i then f j v else 0 := by
  classical
  let t := Finset.univ.filter (R.address j).Accepted
  let u := s.filter (R.legal j)
  let g (a : α) := if (R.go (j,a)).1 = i then (R.path f hf).amp (j,a) else 0
  have hs : (∑ a ∈ t, g a) = (R.path f hf).raw i j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    have h : ¬(R.address j).Accepted a := fun hx => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    simp [g, path, h]
  have ht : (∑ v ∈ u, if R.next j v = i then f j v else 0) =
      ∑ v ∈ s, if R.legal j v ∧ R.next j v = i then f j v else 0 := by
    rw [Finset.sum_filter]
    simp [ite_and]
  rw [← hs, ← ht]
  symm
  let pack (v : Lattice) (hv : v ∈ u) := (R.address j).pack v (Finset.mem_filter.mp hv).2
  apply Finset.sum_bij pack
  · exact fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (R.address j).accepted_pack _ _⟩
  · intro v hv w hw heq
    simpa only [pack, Addresses.read_pack] using congrArg (R.address j).read heq
  · intro a ha
    obtain ⟨hv,hp⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨_, Finset.mem_filter.mpr ⟨he _ _ hv,hv⟩,hp⟩
  · intro v hv
    simp only [g, pack, go_pack, path, Addresses.accepted_pack, ite_true, Addresses.read_pack]

end Transfer
end CoulombDynamics.Leaf
