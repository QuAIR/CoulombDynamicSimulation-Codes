module

public import CoulombDynamics.Leaf.BuildPacket

/-!
# Variable natural powers and repetition gains

Repeated multiplication is used only with a public integer
exponent. A finite selector picks one result when a power
depends on a quantum control word.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr
namespace Formula
variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d J : ℕ} {u v : X → ℕ} {D : X → ℝ}

namespace NatField

variable {n j : ℕ}

def tableCost (n a b : ℕ) := 1+n*(2*a+2*(n+1)+5+b+2)

def table_le (F : ℕ → X → ℕ) (hv : NatField E a v)
    (h : ∀ i, i < n → NatField E b (F i)) (hj : j ≤ n) :
    NatField E (1+j*(2*a+2*(n+1)+5+b+2))
      (fun x => if v x < j then F (v x) x else 0) := by
  induction j with
  | zero =>
    simp only [zero_mul,add_zero,Nat.not_lt_zero,ite_false]
    exact small E 0 le_rfl
  | succ j ih =>
    have hc := choose (hv.eq (small E j (Nat.le_of_succ_le hj))) (h j hj)
      (ih (Nat.le_of_succ_le hj))
    refine (hc.mono ?_).congr ?_
    · rw [Nat.succ_mul j]; omega
    · intro x
      rcases lt_trichotomy (v x) j with hl|he|hg
      · simp [hl,hl.ne,hl.trans (Nat.lt_succ_self _)]
      · simp [he]
      · simp [not_lt.mpr hg.le,hg.ne',not_le.mpr hg]

def table (F : ℕ → X → ℕ) (hv : NatField E a v)
    (h : ∀ i, i < n → NatField E b (F i)) (hj : ∀ x, v x < n) :
    NatField E (tableCost n a b) (fun x => F (v x) x) :=
  (table_le F hv h le_rfl).congr (fun x => ite_eq_left (hj x))

def exponentCost (n a b : ℕ) := tableCost n a (1+n*(b+1))

def exponent (hu : NatField E b u) (hv : NatField E a v) (hj : ∀ x, v x < n) :
    NatField E (exponentCost n a b) (fun x => u x ^ v x) :=
  table (fun j x => u x^j) hv
    (fun j h => (hu.pow j).mono (show _ ≤ 1+n*(b+1) by gcongr)) hj

def gain (hu : NatField E a u) (hv : NatField E b v) :
    Scalar E (a+1+4*(a+b+1+1)+18) (fun x => Leaf.gain (u x) (v x)) :=
  hu.scalar.div (hu.div hv).scalar

def fresh {i : X → ℕ} (hu : NatField E a u) (hv : NatField E b v) (hi : NatField E d i) :
    Flag E (d+(a+b+1+b+1)+3) (fun x => Slots.fresh (v x) (u x) (i x)) :=
  hi.lt ((hu.div hv).mul hv)

end NatField
end Formula
end CoulombDynamics.Leaf
