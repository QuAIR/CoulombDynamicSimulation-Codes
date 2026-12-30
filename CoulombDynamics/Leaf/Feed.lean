module

public import CoulombDynamics.Leaf.BuildGap
public import CoulombDynamics.Leaf.Land

/-!
# Supplying the fields of one local collision

Only the chosen slot and the two endpoint vectors are mutable.
All remaining quantities are computed from the immutable fields.
A bounded lookup gives the exact dyadic radius of the selected shell.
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

structure Feed (I : Type) where
  pair : Condition I
  κ : Fraction I
  width : Fraction I
  bound : Fraction I
  beta : Fraction I
  charge : Fraction I
  location : Fin 3 → Fraction I

namespace Feed
open GapStep

def ticket (I : Type) (i : Fin q) (b : Bool) : Natural (Wire I q) :=
  Natural.ofTerm (var (.inr (.inr (.inl (i,b)))))

def radius (m : ℕ) (x : Natural I) :=
  let l := shellCount (2*m)
  Natural.powerTwo l (x % Natural.literal l)

variable (F : Feed I) (m) (s : ℕ) (on : Bool) (e : Pair q) (i : Fin q)

def make : Attempt (Wire I q) where
  slot := {
    geometry := ⟨F.pair.static _,vector I e.1,vector I e.2⟩
    cutoff := Natural.literal m
    shells := Natural.literal (shellCount (2*m))
    width := Natural.literal (binarySize (shellCount (2*m)))
    capacity := Natural.literal (capacity m)
    shell := ticket I i false
    slot := ticket I i true
    radius := radius m (ticket I i false)
    filtering := Condition.literal on
    κ := fixed q F.κ
    w := fixed q F.width
    bound := fixed q F.bound }
  inv := Fraction.inversePi s
  beta := fixed q F.beta
  charge := fixed q F.charge
  position j := fixed q (F.location j)

variable {m}

theorem ticket_val (b : Bool) :
    (ticket I i b).value (Sum.elim σ (store x r z)) =
      (if b then (r i.val).2.val else (r i.val).1.val) := by
  cases b <;> simp [ticket,store]

theorem aligned :
    (F.make m s on e i).slot.Aligned (Sum.elim σ (store x r z)) (r i.val) := by
  constructor <;> simp only [make,Natural.value_literal,ticket_val,
    Bool.false_eq_true,ite_false,ite_true]
  unfold radius
  rw [Natural.powerTwo_value]
  · simp [ticket_val,Geometry.radius]
  · rw [Natural.value_mod,Natural.value_literal]
    exact Nat.mod_lt _ (shellCount_pos _)

structure Matches (σ : I → ℤ) (p : Parameters) (κ w : ℝ) (M : Marker) : Prop where
  pair : F.pair.holds σ ↔ M.electron
  κval : F.κ.value σ = κ
  width : F.width.value σ = w
  bound : F.bound.value σ = (p.side*w)^2
  beta : F.beta.value σ = p.side⁻¹
  charge : F.charge.value σ = M.charge
  location : ∀ j, (F.location j).value σ = M.location j

theorem run {p : Parameters} {κ w : ℝ} {M : Position q → Marker}
    (h : F.Matches σ p κ w (M e.2)) :
    (F.make m s on e i).run.Matches (Sum.elim σ (store x r z))
      (blow s p κ w on M e x (r i.val)) := by
  have he := (F.make m s on e i).correct (Sum.elim σ (store x r z)) (F.aligned (r:=r) s on e i) s (Fraction.value_inversePi _ _)
  simp only [make,GeometryExpr.read,Condition.holds_static,Condition.holds_literal,
    GapStep.fixed_value,h.pair,h.κval,h.width,h.bound,h.beta,h.charge,
    h.location] at he
  exact he

end Feed
end Walk
end CoulombDynamics.Leaf
