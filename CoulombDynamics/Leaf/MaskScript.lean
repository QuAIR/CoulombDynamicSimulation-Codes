module

public import CoulombDynamics.Leaf.Script

/-!
# Static guards for arithmetic scripts

A guard reads only the immutable registers. Its cost is additive
in the expression weight at each step. A disabled fragment emits
identity factors and leaves every mutable register unchanged.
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

variable {I J : Type} {u : Update I J} {k n b : ℕ} {σ : I → ℤ}
    {r t : J → ℤ} {p : Polar} {c : Script I J}

def Condition.static (d : Condition I) (J : Type) : Condition (I ⊕ J) :=
  ⟨Expr.plug (fun i => var (.inl i)) d.term⟩

@[simp] theorem Condition.holds_static (d : Condition I) (σ : I → ℤ) (r : J → ℤ) :
    (d.static J).holds (Sum.elim σ r) ↔ d.holds σ := by
  simp [static,holds]

theorem Condition.weight_static (d : Condition I) (J : Type) :
    (d.static J).term.weight ≤ 2*d.term.weight :=
  weight_plug _ (t:=1) (fun _ => le_rfl) _

def Update.guard (d : Condition I) (u : Update I J) : Update I J where
  write j := (d.static J).int (u.write j) (var (.inr j))
  factor := (d.static J).polar u.factor (PolarExpr.scalar 1)

namespace Update

variable (d : Condition I)

theorem guard_next (σ : I → ℤ) (r : J → ℤ) :
    (u.guard d).next σ r = if d.holds σ then u.next σ r else r := by
  funext j
  simp only [next,guard,transfer,Condition.eval_int,Condition.holds_static]
  split <;> rfl

theorem guard_value (σ : I → ℤ) (r : J → ℤ) :
    (u.guard d).value σ r = if d.holds σ then u.value σ r else Polar.scalar 1 := by
  simp only [value,guard,Condition.read_polar,Condition.holds_static,
    PolarExpr.read_scalar,Fraction.value_one]

theorem Bounded.guard (h : u.Bounded b) :
    (u.guard d).Bounded (b + 12*d.term.weight+18) := by
  have hd := d.weight_static J
  constructor
  · intro i
    have hi := h.write i
    simp only [Update.guard,Condition.int,choose,weight_branch,weight_one]
    change _ + _ + _ + 1 + 1 ≤ _
    omega
  · have hp := h.factor
    simp only [Update.guard,Condition.polar,Condition.rat,PolarExpr.scalar,PolarExpr.width,
      Fraction.width_select,Fraction.width_one,Fraction.width_zero] at hp ⊢
    omega

end Update

namespace Script

def guard (d : Condition I) (c : Script I J) := c.map (Update.guard d)

variable {d : Condition I}

theorem Run.guard (h : Run k σ c r t p) (hd : d.holds σ) :
    Run k σ (Script.guard d c) r t p := by
  induction h with
  | nil hr => exact Run.nil hr
  | @cons r t u c p hr h ih =>
    have he := Run.cons (u:=u.guard d) hr
      (show Run k σ (Script.guard d c) ((u.guard d).next σ r) t p by
        rwa [Update.guard_next,ite_eq_left hd])
    rwa [Update.guard_value,ite_eq_left hd] at he

theorem off (c : Script I J) (hr : Small k r) (hd : ¬d.holds σ) :
    Run k σ (guard d c) r r (Polar.scalar 1) := by
  induction c with
  | nil => exact Run.nil hr
  | cons u c ih =>
    have he := Run.cons (u:=u.guard d) hr
      (show Run k σ (guard d c) ((u.guard d).next σ r) r (Polar.scalar 1) by
        rwa [Update.guard_next,ite_eq_right hd])
    rwa [Update.guard_value,ite_eq_right hd,Polar.one_combine] at he

theorem Fits.guard (h : Fits c n b) (d : Condition I) :
    Fits (Script.guard d c) n (b+12*d.term.weight+18) := by
  refine ⟨by simpa only [Script.guard,List.length_map] using h.length,?_⟩
  intro a ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  exact (h.steps u hu).guard d

end Script
end CoulombDynamics.Leaf
