module

public import CoulombDynamics.Workspace.Borrow.Records

/-!
# Using clean wires inside an entangled system

The promise is checked locally on every fixed assignment of the other
wires. The squared errors then sum with exactly the original constant.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding
open scoped Classical
open CoulombDynamics.Fermion (ampNorm ampNorm_sq ampNorm_nonneg mass mass_norm_sum)

variable {D U W : Type} [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U]
  [Fintype W] [DecidableEq W]

omit [DecidableEq U] in
theorem zeroOn_pad {ψ : Bits (D ⊕ U) → ℂ} (h : ZeroOn inr ψ) :
    encode (pad D U) *ᵥ (ψ ∘ pad D U) = ψ := by
  funext z
  by_cases hz : z ∈ Set.range (pad D U)
  · obtain ⟨x,rfl⟩ := hz
    rw [encode_on]
    rfl
  rw [encode_off _ _ hz]
  by_contra hn
  apply hz
  refine ⟨z ∘ Sum.inl, ?_⟩
  funext i
  rcases i with i|i
  · rfl
  by_contra he
  exact hn (h i z (Ne.symm he)).symm

theorem place_pad (A : Operator D) (ψ : Bits D → ℂ) :
    (place inl A : Operator (D ⊕ U)) *ᵥ (encode (pad D U) *ᵥ ψ) =
      encode (pad D U) *ᵥ (A *ᵥ ψ) := by
  classical
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  ext z x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [encode_apply, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [place_apply]
  by_cases hz : z ∈ Set.range (pad D U)
  · obtain ⟨y,rfl⟩ := hz
    have he : rest inl (pad D U y) = rest inl (pad D U x) := (rest_left _ _).mpr rfl
    rw [ite_eq_left he, mul_one]
    simp only [(pad D U).injective.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have he (y : Bits D) : z ≠ pad D U y := fun h => hz ⟨y,h.symm⟩
  have h₁ : rest inl (pad D U x) = rest inl (pad D U (z ∘ Sum.inl)) :=
    (rest_left _ _).mpr rfl
  have hh : rest inl z ≠ rest inl (pad D U x) := fun h =>
    he (z ∘ Sum.inl) (bits_ext inl rfl (h.trans h₁))
  simp [he,hh]

theorem clean_action {q : Code (D ⊕ U)} {A : Operator D} {ε : ℝ}
    (hq : Clean (pad D U) (fun _ => True) (Code.compile q) A ε)
    {ψ : Bits (D ⊕ U) → ℂ} (h : ZeroOn inr ψ) :
    ampNorm (Code.eval q *ᵥ ψ - place inl A *ᵥ ψ) ≤ ε * ampNorm ψ := by
  have hc := hq (ψ ∘ pad D U) trivial
  rw [Execution.residual, ← place_pad, zeroOn_pad h, ← ampNorm_encode (pad D U) (ψ ∘ pad D U),
    zeroOn_pad h] at hc
  exact hc

def slice (f : D ↪ W) (ψ : Bits W → ℂ) (r : Bits (Outside f)) (z : Bits D) : ℂ :=
  ψ ((separate f).symm (z,r))

theorem slice_mass (f : D ↪ W) (ψ : Bits W → ℂ) :
    mass ψ = ∑ r, mass (slice f ψ r) := by
  classical
  simp only [mass_norm_sum, slice]
  rw [← Equiv.sum_comp (separate f).symm (fun x => ‖ψ x‖ ^ 2), Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem slice_place (f : D ↪ W) (A : Operator D) (ψ : Bits W → ℂ) (r : Bits (Outside f)) :
    slice f (place f A *ᵥ ψ) r = A *ᵥ slice f ψ r := by
  funext z
  rw [slice, place_mulVec]
  have h₁ : (separate f).symm (z,r) ∘ f = z :=
    congrArg Prod.fst ((separate f).apply_symm_apply _)
  rw [h₁]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h₂ : overwrite f y ((separate f).symm (z,r)) = (separate f).symm (y,r) := by
    apply (separate f).injective
    rw [(separate f).apply_symm_apply]
    exact Prod.ext (overwrite_comp _ _ _)
      ((rest_overwrite _ _ _).trans (congrArg Prod.snd ((separate f).apply_symm_apply _)))
  rw [h₂]
  rfl

omit [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U] in
theorem slice_zero (f : D ↪ W) (s : U ↪ D) {ψ : Bits W → ℂ} (hs : ZeroOn (s.trans f) ψ)
    (r : Bits (Outside f)) : ZeroOn s (slice f ψ r) := by
  intro i z hi
  apply hs i
  have he : (separate f).symm (z,r) ∘ f = z :=
    congrArg Prod.fst ((separate f).apply_symm_apply _)
  exact fun h => hi ((congrFun he _).symm.trans h)

theorem clean_placed {q : Code (D ⊕ U)} {A : Operator D} {ε : ℝ}
    (hq : Clean (pad D U) (fun _ => True) (Code.compile q) A ε)
    (hε : 0 ≤ ε) (f : D ⊕ U ↪ W) {ψ : Bits W → ℂ} (h : ZeroOn (inr.trans f) ψ) :
    ampNorm (Code.eval (Code.onWires f q) *ᵥ ψ - place (inl.trans f) A *ᵥ ψ) ≤
      ε * ampNorm ψ := by
  classical
  apply le_of_sq_le_sq _ (mul_nonneg hε (ampNorm_nonneg _))
  rw [mul_pow, ampNorm_sq, ampNorm_sq, Code.eval_onWires, ← place_trans, slice_mass f,
    slice_mass f ψ, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have he := pow_le_pow_left₀ (ampNorm_nonneg _) (clean_action hq (slice_zero f inr h r)) 2
  rw [mul_pow, ampNorm_sq, ampNorm_sq, ← slice_place, ← slice_place] at he
  exact he

end CoulombDynamics.Workspace.Borrow
