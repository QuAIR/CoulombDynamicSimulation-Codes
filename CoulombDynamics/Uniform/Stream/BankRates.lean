module

public import CoulombDynamics.Uniform.Stream.StackPort

/-!
# Polynomial charges for the fixed integer bank

The work measure counts bounded register instructions. Storage counts
bits of both the live rational stack and the two register banks, with
the scratch cells needed to execute their expressions.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Rotation.Interpreter.Bank

open Execution Overhead

variable {W : Type} {L : ℕ} {p r : Overhead} {s : Source W}

def work (p r : Overhead) : Overhead :=
  2*((rate p r+1)*const feeFixed)+2

def footprint (p r : Overhead) : Overhead :=
  stackBits p r + const feeFixed*(rate p r+1)

theorem work_eq (p r : Overhead) (L : ℕ) :
    work p r L = price (p L) (r L) := rfl

theorem footprint_eq (p r : Overhead) (L : ℕ) :
    footprint p r L =
      rate p r L * (2*rate p r L+3) + feeFixed*(rate p r L+1) := rfl

def Fits (p r : Overhead) (L k : ℕ) (f : Formula) : Prop :=
  let a := rate p r L
  (∀ (i : Kind) (j : ℕ),
    storage ((f.emit.take j).foldl (advance a) []) + Machine.storage (code i) a ≤
      footprint p r L) ∧
  Machine.storage quotient a ≤ footprint p r L ∧
  (f.emit.map charge).sum + Machine.instructions quotient 1 ≤ (a+1)*feeFixed ∧
  readFixed a k f = toFixed f k

theorem fits {f : Formula} {k : ℕ} (h : f.cost+k ≤ rate p r L) :
    Fits p r L k f := by
  have ht := costs_fixed h
  have h' : f.cost ≤ rate p r L := (Nat.le_add_right _ _).trans h
  refine ⟨fun i j => ?_,ht.2.trans (Nat.le_add_left _ _),ht.1,
    (readFixed_eq h).trans (fixed_eq _ _)⟩
  have hx := (stats h' i j).2.2
  exact hx.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (show commands ≤ feeFixed by unfold feeFixed; omega)) _)

theorem equipment (h : Admitted (r L) s) (p : Overhead) :
    Fits p r L (bits (p L+1)) s.2.mass ∧
    Fits p r L (p L+4) (angleScript (p L) s.2.angle s.2.piScale) ∧
    bill (p L) s ≤ work p r L :=
  ⟨fits (Script.within h.1 (p L)).1,fits (Script.within h.1 (p L)).2,bill_le h (p L)⟩

end CoulombDynamics.Uniform.Rotation.Interpreter.Bank
