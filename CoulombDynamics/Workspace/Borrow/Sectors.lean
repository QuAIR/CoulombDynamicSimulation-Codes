module

public import CoulombDynamics.Workspace.Borrow.Transfer
public import CoulombDynamics.Workspace.Borrow.ProjectionBound

/-!
# Coherent sum over variable active subsystems

For each immutable seed the window may have a different number of
states. Output errors have disjoint support on the untouched seed wires.
Their squared norms therefore add without a factor for the seed space.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding
open CoulombDynamics.Fermion (ampNorm ampNorm_sq ampNorm_nonneg mass mass_norm_sum
  mass_sum_orthogonal)
open scoped Matrix.Norms.L2Operator Classical

variable {W D R X α β γ : Type} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R] [Fintype γ] [DecidableEq γ]

theorem fixed_clean {f : D ⊕ R ↪ W} {e : α ↪ Bits W} {d : γ ↪ Bits D}
    {r : α → γ} {V : Matrix γ γ ℂ} {U : Matrix α α ℂ}
    (h : Restriction (inl.trans f) e d r V U)
    (hz : ∀ x j, e x (f (.inr j)) = 0) {q : Program (D ⊕ R)} {η : ℝ}
    (hq : ‖Program.eval q * encode (d.trans (pad D R)) - encode (d.trans (pad D R)) * V‖ ≤ η) :
    Clean e (fun _ => True) (Program.onWires f q) U η := by
  intro ψ _
  have h₀ : ZeroOn (inr.trans f) (encode e *ᵥ ψ) := by
    intro j x hx
    apply encode_off
    rintro ⟨y,rfl⟩
    exact hx (hz _ _)
  have ht := clean_placed_codes (Clean.of_operator hq) ((norm_nonneg _).trans hq)
    f (h.valid ψ) h₀
  rw [ampNorm_encode,mulVec_mulVec _ (place _ _),h.place_eval,← mulVec_mulVec] at ht
  exact ht

def fixSeed (e : α × β ↪ Bits W) (z : β) : α ↪ Bits W :=
  ⟨fun a => e (a,z),fun _ _ h => (Prod.mk.inj (e.injective h)).1⟩

variable [Fintype β] [DecidableEq β]

omit [DecidableEq W] [DecidableEq α] [DecidableEq β] in
theorem encode_fibers (e : α × β ↪ Bits W) (ψ : α × β → ℂ) :
    encode e *ᵥ ψ = ∑ z, encode (fixSeed e z) *ᵥ (fun x => ψ (x,z)) := by
  funext x
  simp only [Finset.sum_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

omit [DecidableEq α] in
theorem residual_fibers (e : α × β ↪ Bits W) (U : β → Matrix α α ℂ)
    (q : Program W) (ψ : α × β → ℂ) :
    Execution.residual e q (blockDiagonal U) ψ =
      ∑ z, Execution.residual (fixSeed e z) q (U z) (fun x => ψ (x,z)) := by
  rw [Execution.residual,encode_fibers,encode_fibers,Matrix.mulVec_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by rw [block_action]; rfl

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem residual_seed {e : α × β ↪ Bits W} {r : β ↪ Bits X}
    {tag : X ↪ W} {f : D ↪ W} (ha : Apart tag f)
    (he : ∀ x z, e (x,z) ∘ tag = r z) (q : Program D)
    (U : Matrix α α ℂ) (z : β) (ψ : α → ℂ) (x : Bits W) (hx : x ∘ tag ≠ r z) :
    Execution.residual (fixSeed e z) (Program.onWires f q) U ψ x = 0 := by
  have ho (y : Bits W) (hy : y ∘ tag ≠ r z) : y ∉ Set.range (fixSeed e z) := by
    rintro ⟨a,rfl⟩
    exact hy (he _ _)
  rw [Execution.residual,Pi.sub_apply,Program.eval_onWires,place_mulVec,
    encode_off _ _ (ho x hx),sub_zero]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hr : overwrite f y x ∘ tag = x ∘ tag := by
    funext i
    exact overwrite_outside _ _ _ (by rintro ⟨j,hj⟩; exact ha i j hj.symm)
  rw [encode_off _ _ (ho _ (by rw [hr]; exact hx)),mul_zero]

omit [DecidableEq α] in
theorem sectors_clean {e : α × β ↪ Bits W} {r : β ↪ Bits X}
    {tag : X ↪ W} {f : D ↪ W} (ha : Apart tag f)
    (he : ∀ x z, e (x,z) ∘ tag = r z) {q : Program D}
    {U : β → Matrix α α ℂ} {η : ℝ} (hη : 0 ≤ η)
    (hq : ∀ z, Clean (fixSeed e z) (fun _ => True) (Program.onWires f q) (U z) η) :
    Clean e (fun _ => True) (Program.onWires f q) (blockDiagonal U) η := by
  intro ψ _
  let φ := fun z x => ψ (x,z)
  let δ := fun z => Execution.residual (fixSeed e z) (Program.onWires f q) (U z) (φ z)
  have hdis (i j : β) (hij : i ≠ j) : Fermion.pair (δ i) (δ j) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases hi : x ∘ tag = r i
    · have hzero : δ j x = 0 := residual_seed ha he q _ _ _ _ (by rw [hi]; exact r.injective.ne hij)
      rw [hzero,mul_zero]
    have hzero : δ i x = 0 := residual_seed ha he q _ _ _ _ hi
    rw [hzero,map_zero,zero_mul]
  have hsum : mass ψ = ∑ z, mass (φ z) := by
    simp only [mass_norm_sum,Fintype.sum_prod_type,φ]
    rw [Finset.sum_comm]
  apply le_of_sq_le_sq _ (mul_nonneg hη (ampNorm_nonneg _))
  rw [residual_fibers,mul_pow,ampNorm_sq,ampNorm_sq,hsum,
    mass_sum_orthogonal δ hdis,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have ht := pow_le_pow_left₀ (ampNorm_nonneg _) (hq z (φ z) trivial) 2
  rw [mul_pow,ampNorm_sq,ampNorm_sq] at ht
  exact ht

end CoulombDynamics.Workspace.Borrow
