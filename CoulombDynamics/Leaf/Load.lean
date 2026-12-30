module

public import CoulombDynamics.Leaf.Dock

/-!
# Composition of the direct cache loader

The three reversible sweeps share the address vector. Only the table
and the two cache payloads change after the address calculation.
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
open Function.Embedding
set_option synthInstance.maxSize 2048

namespace Dock

variable {T F U J B C X M : Type}

variable [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M]

variable (p : Code (U ⊕ J ⊕ M)) (q : Code (T ⊕ J ⊕ B ⊕ X)) (s : Code (J ⊕ C ⊕ X))

def prepare (F : Type) : Code (Full T F U J B C X M) :=
  Code.onWires setup p ++ Code.onWires quantum q ++ Code.onWires source s

theorem prepare_sends (t t' : Bits T) (f : Bits F) (u : Bits U)
    (j : Bits J) (b : Bits B) (c : Bits C)
    (hp : Sends (Code.compile p) (triple u 0 0) (triple u j 0))
    (hq : Sends (Code.compile q) (Sum.elim t (Sum.elim j 0))
      (Sum.elim t' (triple j b 0)))
    (hs : Sends (Code.compile s) (Sum.elim j 0) (triple j c 0)) :
    Sends (Code.compile (prepare p q s F)) (Sum.elim (Sum.elim (Sum.elim t f) u) 0)
      (state t' f u j (Sum.elim b c)) := by
  simp only [prepare,Code.compile_append,Code.compile_onWires]
  apply Sends.append (y:=state t' f u j (Sum.elim b 0))
  · apply Sends.append (y:=state t f u j 0)
    · apply Sends.onWires
      · convert hp using 1 <;> funext i <;> rcases i with _|_|_ <;> rfl
      · rw [rest_eq_iff]
        rintro (g|j|a|k) hi
        · rfl
        · exact False.elim (hi ⟨.inr (.inl j),rfl⟩)
        · rfl
        · rfl
    · apply Sends.onWires
      · convert hq using 1 <;> funext i <;> rcases i with _|_|_|_ <;> rfl
      · rw [rest_eq_iff]
        rintro (((t|f)|u)|j|(b|c)|k) hi
        · exact False.elim (hi ⟨.inl t,rfl⟩)
        · rfl
        · rfl
        · rfl
        · exact False.elim (hi ⟨.inr (.inr (.inl b)),rfl⟩)
        · rfl
        · rfl
  · apply Sends.onWires
    · convert hs using 1 <;> funext i <;> rcases i with _|_|_ <;> rfl
    · rw [rest_eq_iff]
      rintro (g|j|(b|c)|k) hi
      · rfl
      · rfl
      · rfl
      · exact False.elim (hi ⟨.inr (.inl c),rfl⟩)
      · rfl

end Dock
end CoulombDynamics.Leaf
