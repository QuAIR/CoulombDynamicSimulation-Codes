module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.TimedBlock

/-!
# Addressed segment with a shared threshold ticket

The proof needs a reversible path implementation only at representable
mesh indices. Pointwise path error bounds the recovered clean error
without a dependence on the number of addresses or encoded records.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Frame

namespace Query

set_option synthInstance.maxSize 1024

variable {ι D W A : Type} {α β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
  [Fintype W] [Address W] [DecidableEq W] [Fintype α] [Fintype β] [DecidableEq β]
  {b d q w r : ℕ} {F : ℝ → Matrix ι ι ℂ} {L : ℝ}
  (p : Code (((D ⊕ Fin b) ⊕ W) ⊕ A))

def tick (b i : ℕ) : Fin (2^b) := ⟨value (digits b i),value_lt _⟩

theorem tick_eq (i : ℕ) (hi : i < 2^b) : tick b i = ⟨i,hi⟩ := by
  ext
  simp [tick, Nat.mod_eq_of_lt hi]

omit [Address A] in
theorem call_tick (Q : Code (Cell D A b)) (i : ℕ) :
    call Q i = call Q (tick b i).val := by
  rw [tick]
  simp only [call, digits_value]

theorem addressed_clean (hw : width (Fintype.card (A ⊕ W)) b q ≤ w)
    (P : Family ι α (1/2) L 1 F) (hL : L ≤ 2^d) (hb : q+4+d ≤ b)
    (e : ι ↪ Bits D) (c : Bits W ≃ β) (K : Fin (2^b) → Channel ι β)
    (hp : ∀ i, Action (e.trans (stamp D (digits b i.val))) c (K i) p)
    (hK : ∀ i, ‖(K i).matrix - (P.select _ (unit_mesh_mem i.isLt)).path.matrix‖ ≤
      unitError (q+4)) :
    Clean (e.trans (pad _ (Fin w))) (fun _ => True)
      (Code.compile (circuit (addressed p) q hw)) (ordered F 1) (unitError q) := by
  refine circuit_clean _ _ hw P hL hb e (fun i => (K (tick b i)).matrix) ?_ ?_
  · intro i
    rw [call_tick _ i]
    exact reduces_addressed (hp _)
  · intro i hi
    rw [tick_eq i hi]
    exact hK _

theorem tickets_clean [DecidableEq α] (hw : width (Fintype.card (A ⊕ W)) b q ≤ w)
    (P : Family ι α (1/2) L 1 F) (hL : L ≤ 2^d) (hb : q+4+d ≤ b)
    (e : ι ↪ Bits D) (c : Bits W ≃ Fin r × α)
    (K : ∀ i : Fin (2^b), Tickets (P.select _ (unit_mesh_mem i.isLt)).path r)
    (hp : ∀ i, Action (e.trans (stamp D (digits b i.val))) c (K i).channel p)
    (hK : ∀ i x, ‖(K i).value x - (P.select _ (unit_mesh_mem i.isLt)).path.amp x‖ ≤
      unitError (q+4)) :
    Clean (e.trans (pad _ (Fin w))) (fun _ => True)
      (Code.compile (circuit (addressed p) q hw)) (ordered F 1) (unitError q) := by
  apply addressed_clean p hw P hL hb e c (fun i => (K i).channel) hp
  exact fun i => (K i).error (by unfold unitError; positivity) (hK i)

end Query
end CoulombDynamics.Leaf
