module

public import CoulombDynamics.Workspace.Borrow.Return

/-!
# Lifting a clean guarantee on legal codewords through unused registers

The inner call only needs to work on its specified encoding. Each
slice of an entangled state has the same support constraint. Summing
the squared slice errors gives the homogeneous full-register bound.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding
open CoulombDynamics.Fermion (ampNorm ampNorm_sq ampNorm_nonneg)

variable {D U W I : Type} {α : Type*} {w : ℕ}

def Valid (f : D ↪ W) (e : α ↪ Bits D) (ψ : Bits W → ℂ) : Prop :=
  ∀ x, x ∘ f ∉ Set.range e → ψ x = 0

theorem valid_encode {β : Type*} [Fintype β] [Fintype W] [DecidableEq W]
    {f : D ↪ W} {e : α ↪ Bits D} {g : β ↪ Bits W}
    (h : ∀ y, g y ∘ f ∈ Set.range e) (ψ : β → ℂ) :
    Valid f e (encode g *ᵥ ψ) := by
  intro x hx
  exact encode_off _ _ (by rintro ⟨y,rfl⟩; exact hx (h y))

theorem valid_slice {f : D ↪ W} {s : U ↪ D}
    {v : α ↪ Bits U} {ψ : Bits W → ℂ} (h : Valid (s.trans f) v ψ)
    (r : Bits (Outside f)) : Valid s v (slice f ψ r) := by
  intro z hz
  have he : (separate f).symm (z,r) ∘ f = z :=
    congrArg Prod.fst ((separate f).apply_symm_apply _)
  apply h
  simpa only [Function.Embedding.coe_trans,← Function.comp_assoc,he] using hz

variable [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

omit [Fintype D] [DecidableEq D] in
theorem Valid.place {f : D ↪ W} {e : α ↪ Bits D} {ψ : Bits W → ℂ} (h : Valid f e ψ)
    {g : U ↪ W} (hg : Apart g f) (A : Operator U) :
    Valid f e (Execution.place g A *ᵥ ψ) := by
  intro x hx
  rw [place_mulVec]
  exact Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ (h _ (by rw [hg.comp]; exact hx))

omit [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D] in
theorem Bank.loan_valid (B : Bank I W w) (t : Fin w) (l : List I) {f : D ↪ W}
    (hf : B.Avoids f) {e : α ↪ Bits D} {ψ : Bits W → ℂ} (h : Valid f e ψ) :
    Valid f e (Code.eval (B.loan t l) *ᵥ ψ) := by
  induction l generalizing ψ with
  | nil => simpa [loan] using h
  | cons i l ih =>
    have ha : Apart f (attach _ _ (B.disjoint i)) := by
      rintro j (a|a|a)
      · exact hf.1 i _ _
      · exact hf.1 i _ _
      exact hf.2 _ _
    rw [loan,List.flatMap_cons,Code.eval_append,← mulVec_mulVec,borrow,Code.eval_onWires]
    exact ih (h.place ha.symm _)

variable [Fintype α] [DecidableEq α] {e : α ↪ Bits D} {A : Matrix α α ℂ} {ε : ℝ}
  {p : Program (D ⊕ U)}

omit [Fintype W] [DecidableEq W] in
theorem clean_codes (hq : Clean (e.trans (pad D U)) (fun _ => True) p A ε)
    {ψ : Bits (D ⊕ U) → ℂ} (hv : Valid inl e ψ) (h : ZeroOn inr ψ) :
    ampNorm (Program.eval p *ᵥ ψ - place inl (encoded e A) *ᵥ ψ) ≤ ε * ampNorm ψ := by
  let φ := ψ ∘ pad D U ∘ e
  have he : encode e *ᵥ φ = ψ ∘ pad D U := by
    funext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hx
      rw [encode_on]; rfl
    rw [encode_off _ _ hx]
    exact (hv (pad D U x) hx).symm
  have hp : encode (e.trans (pad D U)) *ᵥ φ = ψ := by
    rw [encode_trans,← mulVec_mulVec,he,zeroOn_pad h]
  have hs : place inl (encoded e A) *ᵥ ψ = encode (e.trans (pad D U)) *ᵥ (A *ᵥ φ) := by
    conv_lhs => rw [← hp]
    rw [encode_trans,← mulVec_mulVec,place_pad,encoded_mulVec,← mulVec_mulVec]
  have hh := hq φ trivial
  rw [Execution.residual,hp,← hs] at hh
  rw [← ampNorm_encode (e.trans (pad D U)) φ,hp] at hh
  exact hh

theorem clean_placed_codes (hq : Clean (e.trans (pad D U)) (fun _ => True) p A ε)
    (hε : 0 ≤ ε) (f : D ⊕ U ↪ W) {ψ : Bits W → ℂ}
    (hv : Valid (inl.trans f) e ψ) (h : ZeroOn (inr.trans f) ψ) :
    ampNorm (Program.eval (Program.onWires f p) *ᵥ ψ - place (inl.trans f) (encoded e A) *ᵥ ψ) ≤
      ε * ampNorm ψ := by
  classical
  apply le_of_sq_le_sq _ (mul_nonneg hε (ampNorm_nonneg _))
  rw [mul_pow,ampNorm_sq,ampNorm_sq,Program.eval_onWires,← place_trans,slice_mass f,
    slice_mass f ψ, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have he := pow_le_pow_left₀ (ampNorm_nonneg _)
    (clean_codes hq (valid_slice hv r) (slice_zero f inr h r)) 2
  rw [mul_pow,ampNorm_sq,ampNorm_sq,← slice_place,← slice_place] at he
  exact he

end CoulombDynamics.Workspace.Borrow
