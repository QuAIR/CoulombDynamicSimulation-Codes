module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.StagedAction
public import CoulombDynamics.Leaf.Addressed

/-!
# Uniformly checked staged queries

The same addressed circuit is reused for all clock values. Its
error follows from the channel estimates and the speed bound,
with no dependence on the dimension of the data register.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace
namespace Query

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

variable {ι D I W M : Type} {α : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype M] [Address M] [DecidableEq M] [Fintype I] [Address I] [DecidableEq I]
  [Fintype D] [Address D] [DecidableEq D] [Fintype W] [Address W] [DecidableEq W] [Fintype α] [DecidableEq α]
  {b d q n w r : ℕ} {F : ℝ → Matrix ι ι ℂ} {L : ℝ}
  (A : RawScheme I r) (J : Staging ((D ⊕ Fin b) ⊕ W) M)
  (v : I ↪ (((D ⊕ Fin b) ⊕ W) ⊕ M)) (mask : I → Bool)

theorem staged_clean
    (hw : width (Fintype.card ((M ⊕ (A.protect.check (q+n+8) mask).Aux) ⊕ W)) b q ≤ w)
    (P : Family ι α (1/2) L 1 F) (hL : L ≤ 2^d) (hb : q+4+d ≤ b)
    (e : ι ↪ Bits D) (c : Bits W ≃ Fin (2^(q+n+8)) × α)
    (f : α → α) (hf : Function.Involutive f) (hk : P.Returns f)
    (hm : ∀ i : Fin (2^b), ∀ x j a,
      let E := (packBits (e.trans (stamp D (digits b i.val))) c).trans J.inject
      Mask.act (RawScheme.mask v mask) (E (x,j,a)) = E (x,j,f a))
    (hp : ∀ i : Fin (2^b), (A.expanded v).Reports (q+n+8) n (P.select _ (unit_mesh_mem i.isLt)).path
      ((packBits (e.trans (stamp D (digits b i.val))) c).trans J.inject)) :
    Clean (e.trans (pad _ (Fin w))) (fun _ => True)
      (Code.compile (circuit (addressed (J.run v (A.protect.check (q+n+8) mask).circuit)) q hw))
      (ordered F 1) (unitError q) := by
  choose T hT using fun i : Fin (2^b) =>
    (hp i).compiles (by omega) (RawScheme.mask v mask) f hf (hk _ _) (hm i)
  exact tickets_clean _ hw P hL hb e c (fun i => (T i).tickets)
    (fun i => J.checked_action A v mask (hT i)) (fun i x => (T i).accurate x)

end Query
end CoulombDynamics.Leaf
