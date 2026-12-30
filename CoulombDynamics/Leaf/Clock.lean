module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Recovered
public import CoulombDynamics.Leaf.Isometry
public import CoulombDynamics.Leaf.Restriction

/-!
# A timed leaf segment on clean wires

A single finite circuit acts on data, a time word and a signal.
The physical grid implementation plugs it into each sorted query,
then returns all work to zero within the requested error.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Frame

namespace Query

set_option synthInstance.maxSize 1024

variable {ι D A : Type} {α : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A] [Fintype α]
  {b d w : ℕ} (Q : Code (Cell D A b)) (q : ℕ)
  {F : ℝ → Matrix ι ι ℂ} {L : ℝ}

def gates (a b q length : ℕ) := Layout.segmentGates (b+a) (q+4) b (q+4) length
def width (a b q : ℕ) := Layout.segmentWidth (b+a) (q+4) b (q+4)

def circuit (hw : width (Fintype.card A) b q ≤ w) : Code (D ⊕ Fin w) :=
  (Layout.recovered Q (q+4) (q+4)).codeOn
    ((Layout.width_recovered Q (q+4) (q+4)).trans hw)

theorem length_circuit (hw : width (Fintype.card A) b q ≤ w) :
    (circuit Q q hw).length ≤ gates (Fintype.card A) b q Q.length := by
  rw [circuit, Exact.length_codeOn]
  exact Layout.gates_recovered Q _ _

theorem circuit_clean (hw : width (Fintype.card A) b q ≤ w)
    (P : Family ι α (1/2) L 1 F) (hL : L ≤ 2^d) (hb : q+4+d ≤ b)
    (e : ι ↪ Bits D) (B : ℕ → Matrix ι ι ℂ)
    (hr : ∀ i, Reduces (encode e) (block 0 (call Q i)) (B i))
    (hB : ∀ i (hi : i < 2^b),
      ‖B i - (P.select _ (unit_mesh_mem hi)).path.matrix‖ ≤ unitError (q+4)) :
    Clean (e.trans (pad _ (Fin w))) (fun _ => True)
      (Code.compile (circuit Q q hw)) (ordered F 1) (unitError q) := by
  have h := P.encoded_segment hL hb (call Q) 0 e B (call_unitary Q) hr hB
  unfold circuit
  refine Exact.codeOn_clean _ _ _ _ ?_ h
  exact congrArg (e.trans ·) (Layout.start _ _ _ _ _)

end Query
end CoulombDynamics.Leaf
