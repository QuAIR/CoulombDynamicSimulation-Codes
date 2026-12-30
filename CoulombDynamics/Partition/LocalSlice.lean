module

public import CoulombDynamics.Partition.Subsystem
public import CoulombDynamics.Frame.Local

/-!
# Extracting the operator on a selected set of dynamical sites

The locality certificate controls two separate properties. Distinct
spectator states have zero connecting amplitude. Equal spectators can
be replaced by the same fixed state using independent basis permutations.
Neither property requires every record to be dynamical.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Subsystem

open Matrix
open CoulombDynamics.Frame (Supported pointPermutation)
open scoped Matrix.Norms.L2Operator Classical

variable {I V U β : Type*} {label : I → V} {s : Finset V}
  {A : Matrix (I → β) (I → β) ℂ}
  (p : I → Prop) [DecidablePred p]

abbrev Outside (p : I → Prop) := {i // ¬p i}

def separate (β : Type*) :
    (I → β) ≃ (Subtype p → β) × (Outside p → β) :=
  Equiv.piEquivPiSubtypeProd p (fun _ => β)

theorem separate_apply (x : I → β) :
    separate p β x = (fun i => x i.val, fun i => x i.val) := rfl

theorem merge_apply (x : Subtype p → β) (z : Outside p → β) (i : I) :
    (separate p β).symm (x, z) i = if h : p i then x ⟨i, h⟩ else z ⟨i, h⟩ := rfl

theorem merge_active (x : Subtype p → β) (z : Outside p → β) (i : Subtype p) :
    (separate p β).symm (x, z) i.val = x i := by
  rw [merge_apply, dite_eq_left i.property]

theorem merge_permutation (π : Subtype p → Equiv.Perm β)
    (x : Subtype p → β) (z : Outside p → β) :
    pointPermutation (fun i => if h : p i then π ⟨i, h⟩ else Equiv.refl β)
      ((separate p β).symm (x, z)) =
    (separate p β).symm (pointPermutation π x, z) := by
  funext i
  by_cases hi : p i <;> simp [merge_apply, hi]

theorem slice_supported (z : Outside p → β) (u : Finset U)
    (newLabel : Subtype p → U)
    (h : Supported label s A) (hl : ∀ i : Subtype p, label i.val ∈ s → newLabel i ∈ u) :
    Supported newLabel u (slice (separate p β) z A) := by
  constructor
  · intro x y hxy i hi
    rw [slice_apply] at hxy
    have he := h.spectator hxy i.val (mt (hl i) hi)
    simpa only [merge_active] using he
  · intro π hπ x y
    let σ := fun i => if hi : p i then π ⟨i, hi⟩ else Equiv.refl β
    have hs (i : I) (hi : label i ∈ s) : σ i = Equiv.refl β := by
      unfold σ
      split
      · rename_i hp
        exact hπ _ (hl ⟨i, hp⟩ hi)
      · rfl
    rw [slice_apply, slice_apply, ← merge_permutation, ← merge_permutation]
    exact h.invariant σ hs _ _

theorem spectator_change [DecidableEq β] (x : I → β) (z : Outside p → β) (u : I → β)
    (hu : ∀ i, ¬p i → u i = x i) :
    pointPermutation (fun i => if hi : p i then Equiv.refl β else Equiv.swap (x i) (z ⟨i, hi⟩)) u =
      (separate p β).symm ((separate p β u).1, z) := by
  funext i
  by_cases hi : p i
  · simp [merge_apply, separate_apply, hi]
  · simp [merge_apply, hi, hu i hi]

theorem inflate_slice [DecidableEq β] [DecidableEq (Outside p → β)]
    (z : Outside p → β) (h : Supported label s A)
    (hp : ∀ i, label i ∈ s → p i) :
    inflate (separate p β) (slice (separate p β) z A) = A := by
  ext x y
  rw [inflate_apply]
  split
  · rename_i hxy
    let σ := fun i => if hi : p i then Equiv.refl β else Equiv.swap (x i) (z ⟨i, hi⟩)
    have hσ (i : I) (hi : label i ∈ s) : σ i = Equiv.refl β := dite_eq_left (hp i hi)
    have hy (i : I) (hi : ¬p i) : y i = x i := congrFun hxy.symm ⟨i, hi⟩
    rw [slice_apply, ← spectator_change p x z x (fun _ _ => rfl),
      ← spectator_change p x z y hy]
    exact h.invariant σ hσ x y
  · rename_i hxy
    symm
    by_contra hne
    exact hxy (funext fun i => h.spectator hne i.val (mt (hp i.val) i.property))

end CoulombDynamics.Partition.Subsystem
