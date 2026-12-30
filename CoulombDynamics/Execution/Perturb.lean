module

public import CoulombDynamics.Execution.Pointwise
public import CoulombDynamics.Frame.Sample

/-!
# Physical output errors from two independent passes of local replacements
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution.Pointwise

open Matrix Fermion CoulombDynamics.Frame

open scoped Matrix.Norms.L2Operator

variable {W : Type} [Fintype W] [DecidableEq W] {δ ε : ℝ} {p q : Program W}

theorem cumulative (h : Pointwise δ p q) :
    ‖Program.eval q - Program.eval p‖ ≤ p.length * δ := by
  induction h with
  | nil => simp
  | @cons p q a b _ he _ ih =>
    simp only [Program.eval_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have h := norm_add_le ((Program.eval q - Program.eval p) * b.eval)
      (Program.eval p * (b.eval - a.eval))
    rw [CStarRing.norm_mul_mem_unitary _ (Gate.unitary b),
      CStarRing.norm_mem_unitary_mul _ (Program.unitary p),
      sub_mul,mul_sub,sub_add_sub_cancel] at h
    exact h.trans (add_le_add ih he)

theorem clean {α : Type*} [Fintype α] {e : α ↪ Bits W} {S : (α → ℂ) → Prop}
    {A : Matrix α α ℂ} (k : Pointwise δ p q) (h : Clean e S p A ε) :
    Clean e S q A (ε + p.length * δ) := by
  intro ψ hψ
  have he : residual e q A ψ = residual e p A ψ +
      (Program.eval q - Program.eval p) *ᵥ (encode e *ᵥ ψ) := by
    rw [Matrix.sub_mulVec]
    unfold residual
    abel
  rw [he,add_mul]
  refine (ampNorm_add_le _ _).trans (add_le_add (h _ hψ) ?_)
  refine (Matrix.l2_opNorm_mulVec _ _).trans ?_
  change _ * ampNorm _ ≤ _
  rw [ampNorm_encode]
  exact mul_le_mul_of_nonneg_right k.cumulative (ampNorm_nonneg _)

theorem twice {α : Type*} [Fintype α] {e : α ↪ Bits W} {S : (α → ℂ) → Prop}
    {A : Matrix α α ℂ} {r : Program W} (b : ℕ)
    (k : Pointwise (unitError (b+1)) p q) (l : Pointwise (unitError (b+1)) q r)
    (h : Clean e S p A ε) : Clean e S r A (ε + p.length * unitError b) := by
  apply ((k.trans l).mono _).clean h
  rw [unitError,unitError,pow_succ]
  field_simp
  linarith

end CoulombDynamics.Execution.Pointwise
