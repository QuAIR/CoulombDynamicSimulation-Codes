module

public import CoulombDynamics.Leaf.Projected

/-!
# Conjugating projected circuits by a cache load

The loader only needs a specified action on clean work inputs.
Unitarity implies injectivity on that subspace. This lets a two-sided
invariance proof transfer without making any off-subspace assumption.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace Function.Embedding

set_option synthInstance.maxSize 2048

structure Staging (G A : Type) [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A] where
  code : Code (G ⊕ A)
  output : Bits G → Bits (G ⊕ A)
  sends : ∀ x, Sends (Code.compile code) (Sum.elim x 0) (output x)

namespace Staging

variable {G A B I : Type} [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
  (c : Staging G A) (e : I ↪ G ⊕ A)

def inject : Bits G ↪ Bits (G ⊕ A) where
  toFun := c.output
  inj' x y he := by
    have hx := (c.sends x).inverse
    rw [he] at hx
    have h := congrFun (hx.symm.trans ((c.sends y).inverse)) (Sum.elim x 0)
    rw [ket_apply,ket_apply,ite_eq_left rfl] at h
    split at h
    next hxy => exact funext fun i => congrFun hxy (.inl i)
    · exact False.elim (one_ne_zero h)

abbrev link (G A B : Type) := (Equiv.sumAssoc G A B).toEmbedding

def load (B : Type) : Code ((G ⊕ A) ⊕ B) :=
  Code.onWires inl c.code

def run (p : Code (I ⊕ B)) : Code (G ⊕ A ⊕ B) :=
  Code.onWires (link G A B) (c.load B ++ Code.onWires (Exact.insert e B) p ++ Code.inverse (c.load B))

omit [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] in
theorem length_run (p : Code (I ⊕ B)) :
    (c.run e p).length = c.code.length + p.length + c.code.length := by
  simp [run,load,add_assoc]

theorem before (x : Bits G) (B : Type) [Fintype B] [DecidableEq B] :
    Sends (Code.compile (Code.onWires (inl : G ⊕ A ↪ (G ⊕ A) ⊕ B) c.code))
      (Sum.elim (Sum.elim x 0) 0) (Sum.elim (c.output x) 0) := by
  rw [Code.compile_onWires]
  apply Sends.onWires
  · exact c.sends x
  · rw [rest_eq_iff]
    rintro (i|i) hi
    · exact False.elim (hi ⟨i,rfl⟩)
    · rfl

omit [Fintype I] [DecidableEq I] in
theorem entry (p : Code (I ⊕ B)) (x y : Bits G) :
    Code.eval (c.run e p) (Sum.elim y 0) (Sum.elim x 0) =
      Code.eval (Code.onWires (Exact.insert e B) p)
        (Sum.elim (c.inject y) 0) (Sum.elim (c.inject x) 0) := by
  let q := Code.onWires (inl : G ⊕ A ↪ (G ⊕ A) ⊕ B) c.code
  let t := Code.onWires (Exact.insert e B) p
  have he : c.run e p = Code.onWires (link G A B) (q ++ t ++ Code.inverse q) := rfl
  have hi (x : Bits G) :
      Sum.elim x (0 : Bits (A ⊕ B)) ∘ link G A B =
        Sum.elim (Sum.elim x 0) (0 : Bits B) := by
    funext i
    rcases i with (_|_)|_ <;> rfl
  have hr : rest (link G A B) (Sum.elim y 0) = rest (link G A B) (Sum.elim x 0) := by
    rw [rest_eq_iff]
    intro i hn
    exact False.elim (hn ((Equiv.sumAssoc G A B).surjective i))
  rw [he,Code.eval_onWires,place_apply,hi,hi,ite_eq_left hr,mul_one]
  exact surround q t (c.before y B) (c.before x B)

end Staging
end CoulombDynamics.Leaf
