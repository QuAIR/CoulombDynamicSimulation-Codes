module

public import CoulombDynamics.Workspace.Borrow.Projector
public import CoulombDynamics.Workspace.Borrow.Seeded

/-!
# Restricted operator-norm error on a direct sum of donor promises
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open CoulombDynamics.Model (Config Op)
open scoped Matrix.Norms.L2Operator

variable {n k m g : ℕ} {β W : Type} [Fintype β] [DecidableEq β]
  (p : Fin k × Bool ↪ Fin n)

def seedProjector (m g : ℕ) (β : Type) [DecidableEq β] :=
  blockDiagonal fun _ : β => pairedProjector p m g

theorem seedProjector_contraction (m g : ℕ) (β : Type) [Fintype β] [DecidableEq β] :
    ‖seedProjector p m g β‖ ≤ 1 := by
  apply IsStarProjection.norm_le
  constructor
  · change seedProjector p m g β * _ = _
    rw [seedProjector,← blockDiagonal_mul]
    simp only [pairedProjector_idem]
  change (seedProjector p m g β)ᴴ = _
  simp only [seedProjector,blockDiagonal_conjTranspose,pairedProjector_self]

theorem block_action {α : Type} [Fintype α] (U : β → Matrix α α ℂ)
    (ψ : α × β → ℂ) (z : β) :
    (fun x => (blockDiagonal U *ᵥ ψ) (x,z)) = U z *ᵥ (fun x => ψ (x,z)) := by
  funext x
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul]

theorem seedProjector_apply (ψ : Config n m g × β → ℂ) :
    SeedPaired p (seedProjector p m g β *ᵥ ψ) := by
  intro z
  rw [seedProjector,block_action]
  exact pairedProjector_apply _ _

theorem seedPaired_block {U : β → Op n m g} (h : ∀ z, Respects p (U z))
    {ψ : Config n m g × β → ℂ} (hp : SeedPaired p ψ) :
    SeedPaired p (blockDiagonal U *ᵥ ψ) := by
  intro z
  rw [block_action]
  exact (h z).apply (hp z)

theorem seedPaired_operator [Fintype W] [DecidableEq W]
    {e : Config n m g × β ↪ Bits W} {q : Program W}
    {U : Matrix (Config n m g × β) (Config n m g × β) ℂ} {η : ℝ}
    (hc : Clean e (SeedPaired p) q U η) (hη : 0 ≤ η) :
    ‖(Program.eval q * encode e - encode e * U) * seedProjector p m g β‖ ≤ η := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hη
  intro x
  let ψ := WithLp.ofLp x
  have hh := hc _ (seedProjector_apply p ψ)
  rw [residual_eq,mulVec_mulVec] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ hη)
  have hs := Matrix.l2_opNorm_mulVec (seedProjector p m g β) ψ
  exact hs.trans (mul_le_of_le_one_left (Fermion.ampNorm_nonneg ψ)
    (seedProjector_contraction p m g β))

end CoulombDynamics.Workspace.Borrow
