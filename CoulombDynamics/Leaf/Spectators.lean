module

public import CoulombDynamics.Leaf.TableExpr

/-!
# Spectator records of a selected support

The cache may contain padding and classical charges. Only selected
electronic positions contribute to the kinetic difference. A legal
path changes no spin and no record outside its selected support.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

variable {α σ V : Type*} {n m g : ℕ} {pack : Label n σ → V} {s : Finset V}

structure Respects (pack : Label n σ → V) (s : Finset V) (x y : Config n m g) : Prop where
  spin : ∀ i, (y i).2 = (x i).2
  outside : ∀ i, pack (.inl i) ∉ s → y i = x i

namespace Respects

variable {x y z : Config n m g}

theorem refl (pack : Label n σ → V) (s : Finset V) (x : Config n m g) :
    Respects pack s x x := ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem trans (h : Respects pack s x y) (g : Respects pack s y z) :
    Respects pack s x z :=
  ⟨fun i => (g.spin i).trans (h.spin i),fun i hi => (g.outside i hi).trans (h.outside i hi)⟩

theorem mono (h : Respects pack s x y) {s' : Finset V} (hs : s ⊆ s') :
    Respects pack s' x y := ⟨h.spin,fun i hi => h.outside i (mt (@hs _) hi)⟩

theorem of_moves {d : Fin n → Lattice} (h : Moves d y x)
    (hd : ∀ i, pack (.inl i) ∉ s → d i = 0) : Respects pack s x y := by
  refine ⟨fun i => (h i).1,?_⟩
  intro i hi
  exact Prod.ext (idx_injective _ (by rw [(h i).2,hd i hi,add_zero])) (h i).1

end Respects

namespace Lookup

open scoped Classical

variable (L : Lookup α pack s)

def selected (i : α) := L.valid i ∧ pack (L.read i) ∈ s

def velocity (x : Config n m g) (i : α) : Lattice :=
  if L.selected i then Sum.elim (fun j => idx (x j).1) (fun _ => 0) (L.read i) else 0

theorem unique_selected {i j : α} (hi : L.selected i) (hj : L.selected j)
    (he : L.read i = L.read j) : i = j :=
  (L.complete _ hj.2).unique ⟨hi.1,he⟩ ⟨hj.1,rfl⟩

theorem velocity_electron (x : Config n m g) {i : α} (hi : L.selected i) {j : Fin n}
    (he : L.read i = .inl j) : L.velocity x i = idx (x j).1 := by simp [velocity,hi,he]

theorem velocity_source (x : Config n m g) {i : α} {a : σ}
    (he : L.read i = .inr a) : L.velocity x i = 0 := by simp [velocity,he]

theorem velocity_bound (x : Config n m g) (i : α) :
    boxRadius (L.velocity x i) ≤ m := by
  unfold velocity
  split
  · cases L.read i
    · exact boxRadius_idx_le _
    · simp
  · simp

theorem sum_velocity (x : Config n m g) (i : α) :
    Model.sq (L.velocity x i) =
      ∑ j : Fin n, if L.selected i ∧ L.read i = .inl j then Model.sq (idx (x j).1) else 0 := by
  by_cases hi : L.selected i
  · cases h : L.read i with
    | inl j => simp [velocity,hi,h]
    | inr a => simp [velocity,hi,h,Model.sq]
  · simp [velocity,hi,Model.sq]

variable [Fintype α]

theorem kinetic_sum (x : Config n m g) :
    ∑ i, Model.sq (L.velocity x i) =
      ∑ j : Fin n, if pack (.inl j) ∈ s then Model.sq (idx (x j).1) else 0 := by
  simp_rw [sum_velocity]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : pack (.inl j) ∈ s
  · obtain ⟨i,⟨hi,he⟩,hu⟩ := L.complete _ hj
    have hs : L.selected i := ⟨hi,he.symm ▸ hj⟩
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left ⟨hs,he⟩,ite_eq_left hj]
    · intro b _ hn
      exact ite_eq_right (fun h => hn (hu b ⟨h.1.1,h.2⟩))
    · simp
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i _
    apply ite_eq_right
    rintro ⟨hi,he⟩
    exact hj (he ▸ hi.2)

def kinetic (κ : ℝ) (x : Config n m g) := κ * ∑ i, Model.sq (L.velocity x i)

theorem kinetic_gap (κ : ℝ) {x y : Config n m g} (h : Respects pack s x y) :
    L.kinetic κ y - L.kinetic κ x = energy κ y - energy κ x := by
  rw [kinetic,kinetic,kinetic_sum,kinetic_sum,energy,energy,← mul_sub,← mul_sub,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply congrArg (κ * ·)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : pack (.inl i) ∈ s
  · simp [hi]
  · simp [hi,h.outside i hi]

end Lookup
end CoulombDynamics.Leaf
