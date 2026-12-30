module

public import CoulombDynamics.Workspace.Borrow.Seeded

/-!
# Implementing a restricted matrix on a subset of wires

A basis label specifies the visible data and the spectator bits. If
every nonzero local transition has a lift with the same spectator bits,
the placed circuit has no amplitude outside the full encoding.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open scoped Classical

variable {W D : Type} {α β : Type*} [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem encoded_column (e : α ↪ Bits D) (A : Matrix α α ℂ) (x : α) (y : Bits D) :
    encoded e A y (e x) = (encode e *ᵥ (A *ᵥ ket x)) y := by
  rw [← encoded_mulVec,encode_ket,mulVec_ket]

structure Restriction (f : D ↪ W) (e : α ↪ Bits W) (d : β ↪ Bits D) (r : α → β)
    (V : Matrix β β ℂ) (U : Matrix α α ℂ) : Prop where
  view (x : α) : e x ∘ f = d (r x)
  entries (x y : α) : U y x = V (r y) (r x) * (if rest f (e y) = rest f (e x) then 1 else 0)
  closed (x : α) (z : β) : V z (r x) ≠ 0 →
    ∃ y : α, r y = z ∧ rest f (e y) = rest f (e x)

variable {f : D ↪ W} {e : α ↪ Bits W} {d : β ↪ Bits D} {r : α → β}
  {V : Matrix β β ℂ} {U : Matrix α α ℂ}

omit [DecidableEq D] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem Restriction.valid (h : Restriction f e d r V U) (ψ : α → ℂ) :
    Valid f d (encode e *ᵥ ψ) :=
  valid_encode (fun x => ⟨r x,(h.view x).symm⟩) ψ

theorem Restriction.place_eval (h : Restriction f e d r V U) :
    place f (encoded d V) * encode e = encode e * U := by
  apply on_basis
  intro x
  funext y
  rw [← mulVec_mulVec,encode_ket,mulVec_ket,place_apply,h.view,
    encoded_column,← mulVec_mulVec]
  by_cases hy : y ∈ Set.range e
  · obtain ⟨y,rfl⟩ := hy
    rw [h.view,encode_on,encode_on,mulVec_ket,mulVec_ket,h.entries]
  rw [encode_off _ _ hy]
  by_cases hr : rest f y = rest f (e x)
  · rw [ite_eq_left hr,mul_one]
    by_cases hd : y ∘ f ∈ Set.range d
    · obtain ⟨z,hz⟩ := hd
      rw [← hz,encode_on,mulVec_ket]
      by_contra hv
      obtain ⟨w,hw,hrest⟩ := h.closed x z hv
      exact hy ⟨w,bits_ext f ((h.view w).trans ((congrArg d hw).trans hz)) (hrest.trans hr.symm)⟩
    exact encode_off _ _ hd
  rw [ite_eq_right hr,mul_zero]

end CoulombDynamics.Workspace.Borrow
