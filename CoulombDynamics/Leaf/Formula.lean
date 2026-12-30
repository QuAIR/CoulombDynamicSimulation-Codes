module

public import CoulombDynamics.Leaf.Execute

/-!
# Bounded formulas on static input registers

The same expressions must work on every input of the given type.
The cost parameter bounds expression weight, independently of the
values of the input bits.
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

variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d : ℕ}
  {f g : X → ℕ} {u v : X → ℝ} {p : X → Polar} {A B : X → Prop}

def NatField (E : X → I → ℤ) (a : ℕ) (f : X → ℕ) :=
  { t : Natural I // t.term.weight ≤ a ∧ ∀ x, t.value (E x) = f x }

def Scalar (E : X → I → ℤ) (a : ℕ) (f : X → ℝ) :=
  { t : Fraction I // t.width ≤ a ∧ ∀ x, t.value (E x) = f x }

def Weight (E : X → I → ℤ) (a : ℕ) (f : X → Polar) :=
  { t : PolarExpr I // t.width ≤ a ∧ ∀ x, t.read (E x) = f x }

def Flag (E : X → I → ℤ) (a : ℕ) (A : X → Prop) :=
  { t : Condition I // t.term.weight ≤ a ∧ ∀ x, t.holds (E x) ↔ A x }

def NatField.mono (h : NatField E a f) (he : a ≤ b) : NatField E b f :=
  let ⟨t,ht,h⟩ := h; ⟨t,ht.trans he,h⟩

def Scalar.mono (h : Scalar E a u) (he : a ≤ b) : Scalar E b u :=
  let ⟨t,ht,h⟩ := h; ⟨t,ht.trans he,h⟩

def Weight.mono (h : Weight E a p) (he : a ≤ b) : Weight E b p :=
  let ⟨t,ht,h⟩ := h; ⟨t,ht.trans he,h⟩

def Flag.mono (h : Flag E a A) (he : a ≤ b) : Flag E b A :=
  let ⟨t,ht,h⟩ := h; ⟨t,ht.trans he,h⟩

def NatField.congr (h : NatField E a f) (he : ∀ x, f x = g x) : NatField E a g :=
  funext he ▸ h

def Scalar.congr (h : Scalar E a u) (he : ∀ x, u x = v x) : Scalar E a v :=
  funext he ▸ h

def Flag.congr (h : Flag E a A) (he : ∀ x, A x ↔ B x) : Flag E a B :=
  funext (fun x => propext (he x)) ▸ h

def Flag.not (h : Flag E a A) : Flag E (a+4) (fun x => ¬A x) := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t.compl,Nat.add_le_add_right ht 4,fun x => (Condition.holds_compl _ _).trans
    (not_congr (h x))⟩

def Flag.and (h : Flag E a A) (j : Flag E b B) :
    Flag E (a+b+3) (fun x => A x ∧ B x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,j⟩ := j
  refine ⟨t.both r,?_,fun x => by simp [h,j]⟩
  simp only [Condition.both,choose,weight_branch,weight_one,Expr.weight_zero]
  omega

def Flag.imp (h : Flag E a A) (j : Flag E b B) :
    Flag E (a+b+3) (fun x => A x → B x) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,j⟩ := j
  refine ⟨t.implies r,?_,fun x => by simp [h,j]⟩
  simp only [Condition.implies,choose,weight_branch,weight_one]
  omega

def Flag.or (h : Flag E a A) (j : Flag E b B) :
    Flag E (a+b+11) (fun x => A x ∨ B x) := by
  have hh := h.not.imp j
  exact (hh.mono (b:=a+b+11) (by omega)).congr fun x => by tauto

def Scalar.weight (h : Scalar E a u) :
    Weight E (a+4) (fun x => Polar.scalar (u x)) := by
  obtain ⟨t,ht,h⟩ := h
  refine ⟨PolarExpr.scalar t,?_,fun x => by simp [h]⟩
  simp only [PolarExpr.scalar,PolarExpr.width,Fraction.width_zero]
  omega

end Formula
end CoulombDynamics.Leaf
