module

public import CoulombDynamics.Execution.Encoding
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith

/-!
# Phase-sensitive clean simulation on a promised sector

Errors are homogeneous in the input. Thus the guarantee automatically
holds for coherent superpositions with arbitrary reference labels. The
actual output is compared before any workspace is discarded.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix Fermion
open scoped Matrix.Norms.L2Operator

variable {α : Type*} {W : Type} [Fintype α] [Fintype W] [DecidableEq W]

def residual (e : α ↪ Bits W) (p : Program W) (A : Matrix α α ℂ) (ψ : α → ℂ) : Bits W → ℂ :=
  Program.eval p *ᵥ (encode e *ᵥ ψ) - encode e *ᵥ (A *ᵥ ψ)

def Clean (e : α ↪ Bits W) (S : (α → ℂ) → Prop) (p : Program W) (A : Matrix α α ℂ)
    (ε : ℝ) : Prop :=
  ∀ ψ, S ψ → ampNorm (residual e p A ψ) ≤ ε * ampNorm ψ

variable {e : α ↪ Bits W} {S S' : (α → ℂ) → Prop} {p q : Program W}
    {A B : Matrix α α ℂ} {ε δ : ℝ}

theorem Clean.weaken (h : Clean e S p A ε) (h' : ε ≤ δ) : Clean e S p A δ :=
  fun ψ hψ => (h ψ hψ).trans (mul_le_mul_of_nonneg_right h' (ampNorm_nonneg ψ))

theorem Clean.restrict (h : Clean e S p A ε) (h' : ∀ ψ, S' ψ → S ψ) : Clean e S' p A ε :=
  fun ψ hψ => h ψ (h' ψ hψ)

theorem Clean.input (h : Clean e S p A ε) {ψ : α → ℂ} (hψ : S ψ) (hn : pair ψ ψ = 1) :
    ampNorm (residual e p A ψ) ≤ ε := by
  have hv : mass ψ = 1 := by rw [mass, hn, Complex.one_re]
  simpa only [ampNorm_of_mass hv, mul_one] using h ψ hψ

/-- Squared error in an arbitrary orthonormal basis of a reference system.
Neither a bound on its dimension nor a product-state promise is used. -/
theorem Clean.reference (h : Clean e S p A ε) {R : Type*} (ψ : R → α → ℂ)
    (hψ : ∀ r, S (ψ r)) (hn : HasSum (fun r => mass (ψ r)) 1) :
    Summable (fun r => mass (residual e p A (ψ r))) ∧
      (∑' r, mass (residual e p A (ψ r))) ≤ ε ^ 2 := by
  have hb (r : R) : mass (residual e p A (ψ r)) ≤ ε ^ 2 * mass (ψ r) := by
    rw [← ampNorm_sq, ← ampNorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (ampNorm_nonneg _) (h _ (hψ r)) 2
  have hsum := hn.mul_left (ε^2)
  have hs := Summable.of_nonneg_of_le (fun r => pair_self_nonneg _) hb hsum.summable
  refine ⟨hs, (hs.tsum_le_tsum hb hsum.summable).trans ?_⟩
  rw [hsum.tsum_eq, mul_one]

theorem Clean.finite_reference (h : Clean e S p A ε) {R : Type*} [Fintype R]
    (ψ : R → α → ℂ) (hψ : ∀ r, S (ψ r)) (hn : ∑ r, mass (ψ r) = 1) :
    (∑ r, mass (residual e p A (ψ r))) ≤ ε ^ 2 := by
  have hs : HasSum (fun r => mass (ψ r)) 1 := by
    rw [← hn]
    exact hasSum_fintype _
  simpa only [tsum_fintype] using (h.reference ψ hψ hs).2

theorem residual_eq (e : α ↪ Bits W) (p : Program W) (A : Matrix α α ℂ) (ψ : α → ℂ) :
    residual e p A ψ = (Program.eval p * encode e - encode e * A) *ᵥ ψ := by
  rw [Matrix.sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rfl

variable [DecidableEq α]

theorem Clean.of_operator (h : ‖Program.eval p * encode e - encode e * A‖ ≤ ε) :
    Clean e S p A ε := by
  intro ψ _
  rw [residual_eq]
  exact (Matrix.l2_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right h (ampNorm_nonneg ψ))

theorem Clean.operator (h : Clean e (fun _ => True) p A ε) (he : 0 ≤ ε) :
    ‖Program.eval p * encode e - encode e * A‖ ≤ ε := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ he
  intro ψ
  have ht := h (WithLp.ofLp ψ) trivial
  rw [residual_eq] at ht
  exact ht

theorem Clean.replace (h : Clean e S p A ε) (hab : ‖A - B‖ ≤ δ) : Clean e S p B (ε + δ) := by
  intro ψ hψ
  have eq : residual e p B ψ = residual e p A ψ + encode e *ᵥ ((A - B) *ᵥ ψ) := by
    simp only [residual, Matrix.sub_mulVec, Matrix.mulVec_sub]
    abel
  rw [eq, add_mul]
  refine (ampNorm_add_le _ _).trans (add_le_add (h ψ hψ) ?_)
  rw [ampNorm_encode]
  exact (Matrix.l2_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right hab (ampNorm_nonneg ψ))

theorem Clean.nil (e : α ↪ Bits W) (S : (α → ℂ) → Prop) : Clean e S [] 1 0 := by
  intro ψ _
  simp [residual, ampNorm]

/-- Replace only an ideal prefix. The actual prefix need not restore anything. -/
theorem Clean.append (hp : Clean e S p A ε) (hq : Clean e S' q B δ)
    (hA : A ∈ unitaryGroup _ ℂ) (hs : ∀ ψ, S ψ → S' (A *ᵥ ψ)) :
    Clean e S (p ++ q) (B * A) (ε + δ) := by
  intro ψ hψ
  have eq : residual e (p ++ q) (B * A) ψ =
      Program.eval q *ᵥ residual e p A ψ + residual e q B (A *ᵥ ψ) := by
    simp only [residual, Program.eval_append, Matrix.mulVec_sub, ← mulVec_mulVec]
    abel
  rw [eq, add_mul]
  refine (ampNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [ampNorm_unitary (Program.unitary q)]
    exact hp ψ hψ
  · simpa only [ampNorm_unitary hA] using hq _ (hs ψ hψ)

theorem Clean.inverse (hp : Clean e S p A ε) (hA : A ∈ unitaryGroup _ ℂ)
    (hs : ∀ ψ, S' ψ → S (Aᴴ *ᵥ ψ)) : Clean e S' (Program.inverse p) Aᴴ ε := by
  intro ψ hψ
  have hu : Aᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change Aᴴ * Aᴴᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact hA.1
  have eq : Program.eval p *ᵥ residual e (Program.inverse p) Aᴴ ψ =
      -residual e p A (Aᴴ *ᵥ ψ) := by
    rw [residual, Program.eval_inverse, Matrix.mulVec_sub, mulVec_mulVec,
      show Program.eval p * (Program.eval p)ᴴ = 1 from (Program.unitary p).2,
      one_mulVec, residual, mulVec_mulVec ψ A Aᴴ, show A * Aᴴ = 1 from hA.2, one_mulVec, neg_sub]
  rw [← ampNorm_unitary (Program.unitary p) (residual _ _ _ _), eq]
  have hn (v : Bits W → ℂ) : ampNorm (-v) = ampNorm v := by simp [ampNorm]
  rw [hn]
  simpa only [ampNorm_unitary hu] using hp _ (hs ψ hψ)

end CoulombDynamics.Execution
