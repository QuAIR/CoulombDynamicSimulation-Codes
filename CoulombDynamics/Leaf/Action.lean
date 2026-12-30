module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Wrap

/-!
# From checked addresses to reducing signal blocks

The proof is pointwise on the address register before the uniform
layers. After averaging it gives both left and right matrix identities
for the represented dynamics.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution

variable {ι α κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Reduces.of_entries (e : ι ↪ κ) {X : Matrix κ κ ℂ} {Y : Matrix ι ι ℂ}
    (h : ∀ i j, X (e i) (e j) = Y i j)
    (hr : ∀ x y, X x y ≠ 0 → (x ∈ Set.range e ↔ y ∈ Set.range e)) :
    Reduces (encode e) X Y := by
  constructor
  · ext x j
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hx
      simp [Matrix.mul_apply, e.injective.eq_iff, h]
    · have hz : X x (e j) = 0 := by
        by_contra hn
        exact hx ((hr _ _ hn).mpr ⟨j,rfl⟩)
      have hne (i : ι) : x ≠ e i := fun hi => hx ⟨i,hi.symm⟩
      simp [Matrix.mul_apply, hne, hz]
  · ext i y
    by_cases hy : y ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hy
      simp [Matrix.mul_apply, e.injective.eq_iff, h]
    · have hz : X (e i) y = 0 := by
        by_contra hn
        exact hy ((hr _ _ hn).mp ⟨i,rfl⟩)
      have hne (j : ι) : y ≠ e j := fun hj => hy ⟨j,hj.symm⟩
      simp [Matrix.mul_apply, hne, hz]

variable {D W A : Type} [Fintype D] [DecidableEq D] [Fintype W] [Address W] [DecidableEq W]
  [Fintype A] [DecidableEq A]

def localEntry (p : Code ((D ⊕ W) ⊕ A)) (x y : Bits D) (u v : Bits W) :=
  Code.eval p (Sum.elim (Sum.elim x u) 0) (Sum.elim (Sum.elim y v) 0)

variable [DecidableEq α]

structure Action (e : ι ↪ Bits D) (c : Bits W ≃ α)
    (K : Channel ι α) (p : Code ((D ⊕ W) ⊕ A)) : Prop where
  legal : ∀ x y u v, localEntry p (e x) (e y) u v = K.core (x,c u) (y,c v)
  stable : ∀ x y u v, localEntry p x y u v ≠ 0 → (x ∈ Set.range e ↔ y ∈ Set.range e)

variable [Fintype α] {e : ι ↪ Bits D} {c : Bits W ≃ α} {K : Channel ι α}
  {p : Code ((D ⊕ W) ⊕ A)}

theorem Action.reduces (h : Action e c K p) :
    Reduces (encode e) (block 0 (asCall (wrap p))) K.matrix := by
  apply Reduces.of_entries e
  · intro x y
    rw [wrap_apply]
    change average (fun u => ∑ v, localEntry p (e x) (e y) u v) = _
    simp_rw [h.legal]
    rw [average, Channel.matrix, Matrix.smul_apply, ← K.sum_core, Fintype.card_congr c]
    apply congrArg (_ • ·)
    rw [Finset.sum_comm]
    exact (Equiv.sum_comp c (fun a => ∑ b, K.core (x,c b) (y,a))).trans
      (Finset.sum_congr rfl (fun a _ => Equiv.sum_comp c (fun b => K.core (x,b) (y,a))))
  · intro x y hn
    rw [wrap_apply, average] at hn
    obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (right_ne_zero_of_smul hn)
    obtain ⟨v,_,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    exact h.stable x y u v hv

end CoulombDynamics.Leaf
