module

public import CoulombDynamics.Leaf.WindowClean

/-!
# Closure of verified circuit costs under polynomial bounds

The proof keeps the parameters as functions on a common instance type.
This separates the size estimates for registers from the algebra of the
cost formulas. The overhead is chosen before any instance is supplied.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution

def BoundedBy {X : Type*} (H f : X → ℕ) :=
  { P : Overhead // ∀ x, f x ≤ P (H x) }

namespace BoundedBy

variable {X : Type*} {H f g : X → ℕ}

def input (H : X → ℕ) : BoundedBy H H := ⟨.input, fun _ => le_rfl⟩

def const (a : ℕ) : BoundedBy H (fun _ => a) := ⟨.const a, fun _ => le_rfl⟩

def mono (hf : BoundedBy H f) (h : ∀ x, g x ≤ f x) : BoundedBy H g := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨P,fun x => (h x).trans (hP x)⟩

def add (hf : BoundedBy H f) (hg : BoundedBy H g) :
    BoundedBy H (fun x => f x + g x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P.add Q, fun x => Nat.add_le_add (hP x) (hQ x)⟩

def mul (hf : BoundedBy H f) (hg : BoundedBy H g) :
    BoundedBy H (fun x => f x * g x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P.mul Q, fun x => Nat.mul_le_mul (hP x) (hQ x)⟩

def pow (hf : BoundedBy H f) (k : ℕ) : BoundedBy H (fun x => f x ^ k) := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨P.power k, fun x => Nat.pow_le_pow_left (hP x) k⟩

def walk_codeCount (hf : BoundedBy H f) : BoundedBy H (fun x => Walk.codeCount (f x)) :=
  ((const 4).mul (hf.add (const 1))).mono fun _ => Walk.codeCount_le _

def pos (hf : BoundedBy H f) :
    BoundedBy H (fun x => Fintype.card (Position (f x))) := by
  apply (walk_codeCount hf).mono
  intro x
  simp only [Position, Choice, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Walk.codeCount, mul_comm]
  exact le_rfl

def reg (hf : BoundedBy H f) :
    BoundedBy H (fun x => Fintype.card (Register (f x))) := by
  simp only [Walk.card_register]
  exact add (mul (pos hf) (const 3)) (add (mul hf (const 2)) (add (mul (const 2) hf) (const 4)))

end BoundedBy
end CoulombDynamics.Leaf
