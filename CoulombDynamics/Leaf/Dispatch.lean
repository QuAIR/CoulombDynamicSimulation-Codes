module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Guard
public import CoulombDynamics.Leaf.Isometry

/-!
# Controlled execution inside a packed window

The trigger is an existing wire in the data register. One extra work
wire buffers it around the leaf. All remaining work wires are spectators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution

namespace Guard

variable {ι D A : Type} [Fintype ι] [DecidableEq ι]
  [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A] {w : ℕ}

def wires (D A : Type) [Fintype A] [Address A] (h : Fintype.card A + 1 ≤ w) :
    ((D ⊕ A) ⊕ Unit) ↪ D ⊕ Fin w :=
  Exact.link D A Unit (by rwa [Fintype.card_unit])

def dispatch (i : D) (p : Code (D ⊕ A)) (hw : Fintype.card A + 1 ≤ w) : Code (D ⊕ Fin w) :=
  Code.onWires (wires D A hw) (guard (.inl i) p)

omit [Fintype D] [DecidableEq D] [DecidableEq A] in
theorem length_dispatch (i : D) (p : Code (D ⊕ A)) (hw : Fintype.card A + 1 ≤ w) :
    (dispatch i p hw).length ≤ 5*p.length+2 := by
  rw [dispatch, Code.length_onWires]
  exact guard_length _ _

theorem dispatch_off (i : D) (p : Code (D ⊕ A)) (hw : Fintype.card A + 1 ≤ w)
    (x : Bits D) (hx : x i ≠ 1) :
    Sends (Code.compile (dispatch i p hw)) (Sum.elim x 0) (Sum.elim x 0) := by
  rw [dispatch, Code.compile_onWires]
  apply Sends.onWires _ _ rfl
  have ht : Sum.elim x (0 : Bits (Fin w)) ∘ wires D A hw = pin (D ⊕ A) 0 (Sum.elim x 0) := by
    funext j
    rcases j with (_|_)|_ <;> rfl
  rw [ht]
  exact guard_off (W:=D ⊕ A) (Sum.inl i) p (Sum.elim x 0) hx

theorem dispatch_clean {e : ι ↪ Bits D} {U : Matrix ι ι ℂ} {S : (ι → ℂ) → Prop} {ε : ℝ}
    (i : D) (p : Code (D ⊕ A)) (hw : Fintype.card A + 1 ≤ w) (he : ∀ x, e x i = 1)
    (hc : Clean (e.trans (pad D A)) S (Code.compile p) U ε) :
    Clean (e.trans (pad D (Fin w))) S (Code.compile (dispatch i p hw)) U ε := by
  have h := (guard_clean (e := e.trans (pad D A)) (.inl i) p he hc).onWires (wires D A hw)
  have ht : ((e.trans (pad D A)).trans (pin _ 0)).trans (extendBits (wires D A hw)) =
      e.trans (pad D (Fin w)) := Exact.link_pad e (W:=A) (A:=Unit) (by rwa [Fintype.card_unit])
  rw [ht] at h
  rwa [dispatch, Code.compile_onWires]

end Guard
end CoulombDynamics.Leaf
