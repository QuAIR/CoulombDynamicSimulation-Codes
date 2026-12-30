module

public import CoulombDynamics.Leaf.Feed

/-!
# Polynomial bounds for a collision update

Only the logarithms of the cutoff and capacities enter the weight.
The radius table is linear in the number of dyadic shells.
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
namespace Walk
variable {I : Type} {m q k a b : ℕ}
  {σ : I → ℤ} {c d : Script I (Register q)} {U W : Walk m (Position q)}
  {x : Position q → Lattice} {r : Reel m} {z : Memo q}

structure FitsGrid (m H : ℕ) : Prop where
  cutoff : m ≤ 2^H
  shells : shellCount (2*m) ≤ H
  width : binarySize (shellCount (2*m)) ≤ 2^H
  capacity : Leaf.capacity m ≤ 2^H

namespace Feed
open GapStep

structure Fits (F : Feed I) (a : ℕ) : Prop where
  pair : F.pair.term.weight ≤ a
  κval : F.κ.width ≤ a
  width : F.width.width ≤ a
  bound : F.bound.width ≤ a
  beta : F.beta.width ≤ a
  charge : F.charge.width ≤ a
  location : ∀ j, (F.location j).width ≤ a

def readCost (H s a : ℕ) :=
  2*(1+H*(2*(2*H+16)+2*H+H+12))+3 + H+2*s+2*a+12

def runCost (H s a : ℕ) := (readCost H s a + 1)*Attempt.template.width

variable {H : ℕ} {F : Feed I}

theorem literal_cost (I : Type) {n : ℕ} (h : n ≤ 2^H) :
    (Natural.literal (I:=I) n).term.weight ≤ H+1 := by
  simp only [Natural.literal,weight_lit,Int.natAbs_natCast]
  exact Nat.succ_le_succ ((Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) _))

theorem length_cost (I : Type) (h : FitsGrid m H) :
    (Natural.literal (I:=I) (shellCount (2*m))).term.weight ≤ H+1 := by
  simp only [Natural.literal,weight_lit,Int.natAbs_natCast]
  exact Nat.succ_le_succ ((Nat.log_le_self _ _).trans h.shells)

theorem radius_cost (I : Type) (i : Fin q) (h : FitsGrid m H) :
    (radius m (ticket I i false)).term.weight ≤
      2*(1+H*(2*(2*H+16)+2*H+H+12))+3 := by
  have he : (ticket I i false % Natural.literal (shellCount (2*m))).term.weight ≤ 2*H+16 := by
    have ht := length_cost (Wire I q) h
    have hv : (ticket I i false).term.weight = 5 := rfl
    change (Natural.mod _ _).term.weight ≤ _
    simp only [Natural.mod,rem,weight_mul,weight_quot,weight_sub]
    omega
  apply (Natural.powerTwo_weight _ _).trans
  have hs := h.shells
  gcongr

theorem Fits.cost (hf : F.Fits a) (h : FitsGrid m H) (s : ℕ) (on : Bool)
    (e : Pair q) (i : Fin q) :
    (F.make m s on e i).run.width ≤ runCost H s a := by
  have hc := hf.κval
  have hw := hf.width
  have hb := hf.bound
  have hp := hf.pair
  have hi := hf.beta
  have ha := hf.charge
  have h₁ (v : Fraction I) (hv : v.width ≤ a) (b : Bool) :
      ((fixed q v).fields b).weight ≤ readCost H s a := by
    apply (Fraction.fields_weight _ _).trans
    apply (fixed_width _).trans
    unfold readCost
    omega
  apply Attempt.cost
  intro j
  cases j with
  | pair => exact (F.pair.weight_static _).trans (by unfold readCost; omega)
  | left _ | right _ => change 1 ≤ _; unfold readCost; omega
  | cutoff => exact (literal_cost _ h.cutoff).trans (by unfold readCost; omega)
  | shells => exact (length_cost _ h).trans (by unfold readCost; omega)
  | width => exact (literal_cost _ h.width).trans (by unfold readCost; omega)
  | capacity => exact (literal_cost _ h.capacity).trans (by unfold readCost; omega)
  | shell | slot => change 5 ≤ _; unfold readCost; omega
  | radius => exact (radius_cost I i h).trans (by unfold readCost; omega)
  | filtering => cases on <;> change 1 ≤ _ <;> unfold readCost <;> omega
  | κ b => exact h₁ _ hc b
  | w b => exact h₁ _ hw b
  | bound b => exact h₁ _ hb b
  | inv b =>
    exact ((Fraction.inversePi (I:=Wire I q) s).fields_weight b).trans
      ((Fraction.width_inversePi s).trans (by unfold readCost; omega))
  | beta b => exact h₁ _ hi b
  | charge b => exact h₁ _ ha b
  | position j b => exact h₁ _ (hf.location j) b

end Feed
end Walk
end CoulombDynamics.Leaf
