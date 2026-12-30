module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Query

/-!
# Coherent selectors driven by a network

A reversible Boolean network supplies a control word for a general
unitary whose columns leave that control word unchanged. All output
wires of the network are then erased and are counted as clean work.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace

namespace Exact

variable {ι : Type*} {I O D : Type} [Fintype ι] [DecidableEq ι]
  [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O] [Fintype D] [DecidableEq D]

def controlInput (I : Type) (e : ι ≃ Bits D) : (ι × Bits I) ↪ Bits (I ⊕ D) :=
  ((Equiv.prodComm ι (Bits I)).trans
    ((Equiv.prodCongr (Equiv.refl _) e).trans (splitBits I D).symm)).toEmbedding

variable (e : ι ≃ Bits D) (f : Network I O) (p : Code (O ⊕ D))
  (X : Bits O → Operator D) (Y : Bits I → Matrix ι ι ℂ)
  (hp : ∀ u x, Code.eval p *ᵥ ket (Sum.elim u x) =
    ∑ z, X u z x • ket (Sum.elim u z))
  (hY : ∀ v x y, X (f.run v) (e x) (e y) = Y v x y)

def switched : Exact (controlInput I e) (blockDiagonal Y) := by
  refine byColumns (f.conditional p) ?_
  rintro ⟨i,v⟩
  change Code.eval (f.conditional p) *ᵥ ket (Sum.elim (Sum.elim v (e i)) 0) = _
  rw [f.eval_conditional p v (e i) (fun z => X (f.run v) z (e i)) (hp _ _),
    ← Equiv.sum_comp e (fun z => X (f.run v) z (e i) • ket (Sum.elim (Sum.elim v z) 0)),
    Fintype.sum_prod_type]
  simp only [blockDiagonal_apply, hY, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rfl

@[simp] theorem gates_switched :
    (switched e f p X Y hp hY).gates = 2*f.cost + p.length := f.length_conditional p

@[simp] theorem width_switched :
    (switched e f p X Y hp hY).width = Fintype.card O + f.memory := Fintype.card_sum

end Exact

namespace Query

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  {b p c : ℕ} (Q : Code (Cell D A b))

abbrev Coin (p b c : ℕ) := Bits (Grid.CoinWires p b c)

abbrev selectedWord (i : Fin (p+1)) (u : Coin p b c) :=
  chosen Q ((Workspace.Sampling.step p b c i).run u)

def step (i : Fin (p+1)) (c : ℕ) :
    Exact (Exact.controlInput (Grid.CoinWires p b c) (splitBits D (Fin b ⊕ A)).symm)
      (blockDiagonal (selectedWord (p := p) (c := c) Q i)) :=
  Exact.switched _ (Workspace.Sampling.step p b c i) (controlled Q) (active Q) _
    (eval_controlled Q) (fun _ => chosen_entry _ _)

def stepBound (p b gates : ℕ) := 2 * Workspace.Sampling.stepCost p b + 5*(gates+2*b)

theorem gates_step (i : Fin (p+1)) (c : ℕ) :
    (step Q i c).gates ≤ stepBound p b Q.length := by
  rw [step, Exact.gates_switched, stepBound]
  exact Nat.add_le_add (Nat.mul_le_mul_left _
    ((Network.cost_le _).trans (Workspace.Sampling.size_step _ _ _ _))) (length_controlled Q)

theorem width_step (i : Fin (p+1)) (c : ℕ) :
    (step Q i c).width ≤ 1+b+Workspace.Sampling.stepCost p b := by
  rw [step, Exact.width_switched, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  exact Nat.add_le_add_left ((Network.memory_le _).trans (Workspace.Sampling.size_step _ _ _ _)) _

end Query
end CoulombDynamics.Leaf
