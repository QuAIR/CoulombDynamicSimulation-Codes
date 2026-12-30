module

public import CoulombDynamics.Execution.Clean
public import CoulombDynamics.Execution.Composition
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Local gate accuracy and chronological replacement
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix Fermion

open scoped Matrix.Norms.L2Operator

variable {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

/-- Padding by idle wires is a star homomorphism. -/
def placement (i : U ↪ W) : Operator U →⋆ₙₐ[ℂ] Operator W where
  toFun := place i
  map_zero' := by ext; simp [place]
  map_add' := by intros; ext; simp [place]; split <;> simp
  map_smul' := by intros; ext; simp [place]
  map_mul' := place_mul i
  map_star' A := (place_star i A).symm

theorem place_error (i : U ↪ W) (A B : Operator U) :
    ‖place i A - place i B‖ ≤ ‖A - B‖ := by
  have h := NonUnitalStarAlgHom.norm_apply_le (placement i) (A - B)
  rw [map_sub] at h
  exact h

variable {δ ε : ℝ}

/-- Replacing the operation of a token preserves its arity and its wires. -/
structure Approximation (δ : ℝ) where
  ops : (a : Token) → Operator (Fin a.width)
  unitary : ∀ a, ops a ∈ unitaryGroup _ ℂ
  error : ∀ a, ‖ops a - a.matrix‖ ≤ δ

namespace Approximation

variable (a : Approximation δ)

def gate (b : Gate W) : Gate W :=
  ⟨⟨b.token.width,b.token.legal,a.ops b.token,a.unitary _⟩,b.wires⟩

omit [Fintype W] [DecidableEq W] in
@[simp] theorem support (b : Gate W) : (a.gate b).support = b.support := rfl

omit [Fintype W] in
@[simp] theorem touches (p : Program W) :
    Program.support (p.map a.gate) = Program.support p := by
  induction p with
  | nil => rfl
  | cons b p ih => simp only [List.map_cons,Program.support_cons,support,ih]

omit [Fintype W] in
theorem depth {p : Program W} {d : ℕ} (h : RunsIn p d) : RunsIn (p.map a.gate) d := by
  induction h with
  | empty => exact .empty
  | single b => exact .single _
  | serial _ _ ih jh => rw [List.map_append]; exact ih.serial jh
  | parallel _ _ hd ih jh =>
    rw [List.map_append]
    exact ih.parallel jh (by rw [touches,touches]; exact hd)
  | weaken _ h ih => exact ih.weaken h

theorem eval (b : Gate W) : ‖(a.gate b).eval - b.eval‖ ≤ δ :=
  (place_error b.wires _ _).trans (a.error _)

theorem cumulative (p : Program W) :
    ‖Program.eval (p.map a.gate) - Program.eval p‖ ≤ p.length * δ := by
  induction p with
  | nil => simp
  | cons b p ih =>
    simp only [List.map_cons,Program.eval_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    have h := norm_add_le ((Program.eval (p.map a.gate) - Program.eval p) * (a.gate b).eval)
      (Program.eval p * ((a.gate b).eval - b.eval))
    rw [CStarRing.norm_mul_mem_unitary _ (Gate.unitary (a.gate b)),
      CStarRing.norm_mem_unitary_mul _ (Program.unitary p),
      sub_mul, mul_sub, sub_add_sub_cancel] at h
    exact h.trans (add_le_add ih (a.eval _))

theorem clean {α : Type*} [Fintype α] {e : α ↪ Bits W} {p : Program W}
    {S : (α → ℂ) → Prop} {A : Matrix α α ℂ} (h : Clean e S p A ε) :
    Clean e S (p.map a.gate) A (ε + p.length * δ) := by
  intro ψ hψ
  have he : residual e (p.map a.gate) A ψ = residual e p A ψ +
      (Program.eval (p.map a.gate) - Program.eval p) *ᵥ (encode e *ᵥ ψ) := by
    rw [Matrix.sub_mulVec]
    unfold residual
    abel
  rw [he,add_mul]
  refine (ampNorm_add_le _ _).trans (add_le_add (h _ hψ) ?_)
  refine (Matrix.l2_opNorm_mulVec _ _).trans ?_
  change _ * ampNorm _ ≤ _
  rw [ampNorm_encode]
  exact mul_le_mul_of_nonneg_right (a.cumulative p) (ampNorm_nonneg _)

end Approximation

end CoulombDynamics.Execution
