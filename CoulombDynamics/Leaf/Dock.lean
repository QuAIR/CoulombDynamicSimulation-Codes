module

public import CoulombDynamics.Leaf.Staging

/-!
# Wires for the direct cache

The front contains the original table, clock and path. There is only
one vector of addresses. The quantum and classical sweeps share the
prefix work register.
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

abbrev Front (T F U : Type) := (T ⊕ F) ⊕ U
abbrev Buffer (J B C X M : Type) := J ⊕ (B ⊕ C) ⊕ X ⊕ M
abbrev Full (T F U J B C X M : Type) := Front T F U ⊕ Buffer J B C X M

def setup : (U ⊕ J ⊕ M) ↪ Full T F U J B C X M where
  toFun
    | .inl u => .inl (.inr u)
    | .inr (.inl j) => .inr (.inl j)
    | .inr (.inr m) => .inr (.inr (.inr (.inr m)))
  inj' := by rintro (u|j|m) (v|k|n) h <;> simp_all

def quantum : (T ⊕ J ⊕ B ⊕ X) ↪ Full T F U J B C X M where
  toFun
    | .inl t => .inl (.inl (.inl t))
    | .inr (.inl j) => .inr (.inl j)
    | .inr (.inr (.inl b)) => .inr (.inr (.inl (.inl b)))
    | .inr (.inr (.inr x)) => .inr (.inr (.inr (.inl x)))
  inj' := by rintro (t|j|b|x) (s|k|a|y) h <;> simp_all

def source : (J ⊕ C ⊕ X) ↪ Full T F U J B C X M where
  toFun
    | .inl j => .inr (.inl j)
    | .inr (.inl c) => .inr (.inr (.inl (.inr c)))
    | .inr (.inr x) => .inr (.inr (.inr (.inl x)))
  inj' := by rintro (j|c|x) (k|a|y) h <;> simp_all

def use : Front (B ⊕ C) F U ↪ Full T F U J B C X M where
  toFun
    | .inl (.inl a) => .inr (.inr (.inl a))
    | .inl (.inr f) => .inl (.inl (.inr f))
    | .inr u => .inl (.inr u)
  inj' := by rintro ((a|f)|u) ((b|g)|v) h <;> simp_all

def state (t : Bits T) (f : Bits F) (u : Bits U) (j : Bits J) (a : Bits (B ⊕ C)) :
    Bits (Full T F U J B C X M) :=
  Sum.elim (Sum.elim (Sum.elim t f) u) (Sum.elim j (Sum.elim a 0))

variable (X M : Type) (t : Bits T) (f : Bits F) (u : Bits U)
  (j : Bits J) (b : Bits B) (c : Bits C)

theorem project (a : Bits (B ⊕ C)) :
    state (X:=X) (M:=M) t f u j a ∘ use = Sum.elim (Sum.elim a f) u := by
  funext i
  rcases i with (_|_)|_ <;> rfl

theorem outside {f' : Bits F} {u' : Bits U} {a a' : Bits (B ⊕ C)} :
    rest use (state (X:=X) (M:=M) t f u j a) =
      rest use (state (X:=X) (M:=M) t f' u' j a') := by
  rw [rest_eq_iff]
  rintro (((t|f)|u)|j|a|x) hi
  · rfl
  · exact False.elim (hi ⟨.inl (.inr f),rfl⟩)
  · exact False.elim (hi ⟨.inr u,rfl⟩)
  · rfl
  · exact False.elim (hi ⟨.inl (.inl a),rfl⟩)
  · rfl

end Dock
end CoulombDynamics.Leaf
