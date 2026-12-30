module

public import CoulombDynamics.Frame.Gap

/-!
# Matrix support and disjoint commutators

Labels may include immutable records, hence the map from dynamical sites
to labels need not be onto. A supported operator fixes the spectators and
its entries are invariant under every relabeling of spectator basis states.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


variable {α ι β : Type*} (label : ι → α)

/-- An independent basis permutation at each site. -/
def pointPermutation (π : ι → Equiv.Perm β) : Equiv.Perm (ι → β) where
  toFun x i := π i (x i)
  invFun x i := (π i).symm (x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

@[simp] theorem pointPermutation_apply (π : ι → Equiv.Perm β) (x : ι → β) (i : ι) :
    pointPermutation π x i = π i (x i) := rfl

structure Supported (s : Finset α) (X : Matrix (ι → β) (ι → β) ℂ) : Prop where
  spectator : ∀ {x y}, X x y ≠ 0 → ∀ i, label i ∉ s → x i = y i
  invariant : ∀ (π : ι → Equiv.Perm β), (∀ i, label i ∈ s → π i = Equiv.refl β) →
    ∀ x y, X (pointPermutation π x) (pointPermutation π y) = X x y

namespace Supported

variable {label} {s t : Finset α} {X Y : Matrix (ι → β) (ι → β) ℂ}

theorem mono (h : Supported label s X) (hst : s ⊆ t) : Supported label t X where
  spectator hz i hi := h.spectator hz i (fun h' => hi (hst h'))
  invariant π hπ := h.invariant π (fun i hi => hπ i (hst hi))

theorem zero : Supported label s (0 : Matrix (ι → β) (ι → β) ℂ) where
  spectator h := False.elim (h rfl)
  invariant _ _ _ _ := rfl

theorem sub (h : Supported label s X) (g : Supported label s Y) : Supported label s (X - Y) where
  spectator {x y} hz i hi := by
    by_cases hx : X x y = 0
    · have hy : Y x y ≠ 0 := fun hy => hz (by simp [hx, hy])
      exact g.spectator hy i hi
    · exact h.spectator hx i hi
  invariant π hπ x y := by simp only [Matrix.sub_apply, h.invariant π hπ, g.invariant π hπ]

theorem smul (h : Supported label s X) (c : ℂ) : Supported label s (c • X) where
  spectator {x y} hz := h.spectator (show X x y ≠ 0 from fun hxy => hz (by simp [hxy]))
  invariant π hπ x y := by simp only [Matrix.smul_apply, h.invariant π hπ]

theorem sum {κ : Type*} {u : Finset κ} {A : κ → Matrix (ι → β) (ι → β) ℂ}
    (h : ∀ i ∈ u, Supported label s (A i)) : Supported label s (∑ i ∈ u, A i) where
  spectator {x y} hz j hj := by
    rw [Matrix.sum_apply] at hz
    obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact (h i hi).spectator hi' j hj
  invariant π hπ x y := by
    simp only [Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (h i hi).invariant π hπ x y

variable [Fintype ι]

/-- A diagonal difference of additive energies ignores all spectators. -/
theorem gap (h : Supported label s X) (E : (ι → β) → ℝ) (e : ι → β → ℝ)
    (he : ∀ x, E x = ∑ i, e i (x i)) (π : ι → Equiv.Perm β)
    (hπ : ∀ i, label i ∈ s → π i = Equiv.refl β) (x y : ι → β) (hx : X x y ≠ 0) :
    E (pointPermutation π x) - E (pointPermutation π y) = E x - E y := by
  simp only [he, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : label i ∈ s
  · simp [hπ i hi]
  · simp [h.spectator hx i hi]

theorem low (h : Supported label s X) (E : (ι → β) → ℝ) (e : ι → β → ℝ)
    (he : ∀ x, E x = ∑ i, e i (x i)) (D : ℝ) : Supported label s (Frame.low E D X) where
  spectator {x y} hz := h.spectator (show X x y ≠ 0 from fun he => hz (by simp [low_apply, he]))
  invariant π hπ x y := by
    by_cases hx : X x y = 0
    · simp only [low_apply, h.invariant π hπ, hx, ite_self]
    · simp only [low_apply, h.invariant π hπ, h.gap E e he π hπ x y hx]

theorem invGap (h : Supported label s X) (E : (ι → β) → ℝ) (e : ι → β → ℝ)
    (he : ∀ x, E x = ∑ i, e i (x i)) (D : ℝ) : Supported label s (Frame.invGap E D X) where
  spectator {x y} hz := h.spectator
    (show X x y ≠ 0 from fun he => hz (by simp [invGap_apply, he]))
  invariant π hπ x y := by
    by_cases hx : X x y = 0
    · simp [invGap_apply, h.invariant π hπ, hx]
    · simp only [invGap_apply, h.invariant π hπ, h.gap E e he π hπ x y hx]

variable [DecidableEq ι] [Fintype β]

theorem mul (h : Supported label s X) (g : Supported label s Y) : Supported label s (X * Y) where
  spectator {x y} hz i hi := by
    rw [Matrix.mul_apply] at hz
    obtain ⟨z, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp he
    exact (h.spectator hx i hi).trans (g.spectator hy i hi)
  invariant π hπ x y := by
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (pointPermutation π)
      (fun z => X (pointPermutation π x) z * Y z (pointPermutation π y))]
    simp only [h.invariant π hπ, g.invariant π hπ]

variable [DecidableEq α]

theorem bracket (h : Supported label s X) (g : Supported label t Y) :
    Supported label (s ∪ t) (Frame.bracket X Y) := by
  have hx : Supported label (s ∪ t) X := h.mono Finset.subset_union_left
  have hy : Supported label (s ∪ t) Y := g.mono Finset.subset_union_right
  exact (hx.mul hy).sub (hy.mul hx)

/-- Disjoint entries commute even after applying gap filters. -/
theorem commute (h : Supported label s X) (g : Supported label t Y) (hst : Disjoint s t) :
    Commute X Y := by
  classical
  have ht i (hi : label i ∈ s) : label i ∉ t := Finset.disjoint_left.mp hst hi
  change X * Y = Y * X
  ext x y
  let z := fun i => if label i ∈ s then y i else x i
  let w := fun i => if label i ∈ s then x i else y i
  have hxy : (X * Y) x y = X x z * Y z y := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single_of_mem z (Finset.mem_univ z)
    intro a _ ha
    by_contra hn
    obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hn
    apply ha
    funext i
    by_cases hi : label i ∈ s
    · simpa only [z, ite_eq_left hi] using g.spectator hy i (ht i hi)
    · simpa only [z, ite_eq_right hi] using (h.spectator hx i hi).symm
  have hyx : (Y * X) x y = Y x w * X w y := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single_of_mem w (Finset.mem_univ w)
    intro a _ ha
    by_contra hn
    obtain ⟨hy, hx⟩ := mul_ne_zero_iff.mp hn
    apply ha
    funext i
    by_cases hi : label i ∈ s
    · simpa only [w, ite_eq_left hi] using (g.spectator hy i (ht i hi)).symm
    · simpa only [w, ite_eq_right hi] using h.spectator hx i hi
  let π := fun i => if label i ∈ s then Equiv.refl β else Equiv.swap (x i) (y i)
  let τ := fun i => if label i ∈ s then Equiv.swap (x i) (y i) else Equiv.refl β
  have h₁ : pointPermutation π x = w := by
    funext i
    by_cases hi : label i ∈ s <;> simp [π, w, hi]
  have h₂ : pointPermutation π z = y := by
    funext i
    by_cases hi : label i ∈ s <;> simp [π, z, hi]
  have h₃ : pointPermutation τ z = x := by
    funext i
    by_cases hi : label i ∈ s <;> simp [τ, z, hi]
  have h₄ : pointPermutation τ y = w := by
    funext i
    by_cases hi : label i ∈ s <;> simp [τ, w, hi]
  have hpπ i (hi : label i ∈ s) : π i = Equiv.refl β := ite_eq_left hi
  have hpτ i (hi : label i ∈ t) : τ i = Equiv.refl β := ite_eq_right (fun hs => ht i hs hi)
  rw [hxy, hyx, ← h.invariant π hpπ x z, ← g.invariant τ hpτ z y, h₁, h₂, h₃, h₄, mul_comm]

theorem bracket_zero (h : Supported label s X) (g : Supported label t Y) (hst : Disjoint s t) :
    Frame.bracket X Y = 0 := sub_eq_zero.mpr (h.commute g hst).eq

end Supported
end CoulombDynamics.Frame
