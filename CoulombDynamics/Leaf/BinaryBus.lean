module

public import CoulombDynamics.Leaf.Bus

/-!
# Word conversion in either direction

The input conversion accumulates the prefix value. Extraction
uses division by a fixed power of two, including at width zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Expr
namespace Formula
variable {X : Type*} {I D J : Type} {E : X → I → ℤ} {a b d w : ℕ}
  {x y : X → Bits D} {f : X → ℕ} {u v : X → ℤ} {A : X → Prop}

variable {z : X → Word w}

def wordCost (w a : ℕ) := 1+w*(a+5+(w+1)+1+1)

def Bus.prefix (h : Bus E a z) (j : ℕ) (hj : j ≤ w) :
    NatField E (1+j*(a+5+(w+1)+1+1)) (fun s => low (z s) j) := by
  induction j with
  | zero =>
    simp only [Workspace.low_zero,zero_mul,add_zero]
    exact NatField.small E 0 le_rfl
  | succ j ih =>
    let i : Fin w := ⟨j,hj⟩
    have hb := Flag.toNat (x:=fun s => z s i) (h i)
    have hc := NatField.bounded E (2^j) (Nat.pow_le_pow_right (by decide) (show j ≤ w by omega))
    refine (((ih (by omega)).add (hb.mul hc)).mono ?_).congr ?_
    · rw [Nat.succ_mul j]; omega
    · intro s
      exact (low_succ _ i).symm

def Bus.word (h : Bus E a z) : NatField E (wordCost w a) (fun s => value (z s)) :=
  (h.prefix w le_rfl).congr (fun _ => low_full _)

def digitCost (w a : ℕ) := 2*(2*(a+(w+1)+1)+2*3+4)+2*2+5

def NatField.digits (h : NatField E a f) (w : ℕ) :
    Bus E (digitCost w a) (fun s => Workspace.digits w (f s)) := by
  intro i
  have hc := bounded E (2^i.val) (Nat.pow_le_pow_right (by decide) i.isLt.le)
  refine (((h.div hc).mod (small E 2 le_rfl)).eq (small E 1 le_rfl)).congr ?_
  intro s
  rw [← digit,Fin.ext_iff]
  rfl

def readBits (h : NatField E a (fun s => value (z s))) : Bus E (digitCost w a) z :=
  (h.digits w).congr (fun _ => digits_value _)

end Formula
end CoulombDynamics.Leaf
