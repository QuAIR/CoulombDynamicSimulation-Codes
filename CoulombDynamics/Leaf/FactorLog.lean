module

public import CoulombDynamics.Leaf.Script

/-!
# Register layout for the emitted factors

Each factor contributes six signed integer registers. Loading a
stored positive denominator is exact, and the expressions for all
three fields have constant size.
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

abbrev FactorCell := Fin 3 × Bool

namespace PolarExpr
variable {I J : Type} (x : PolarExpr I)

def part (i : Fin 3) : Fraction I :=
  if i = 0 then x.scale else if i = 1 then x.radians else x.turns

def store (i : FactorCell) := (x.part i.1).fields i.2

def restore (f : FactorCell → J) : PolarExpr J where
  scale := Fraction.load (fun b => var (f (0,b)))
  radians := Fraction.load (fun b => var (f (1,b)))
  turns := Fraction.load (fun b => var (f (2,b)))

theorem store_weight (i : FactorCell) : (x.store i).weight ≤ x.width := by
  apply (Fraction.fields_weight _ _).trans
  unfold part width
  split
  · omega
  · split <;> omega

theorem restore_part (ρ : I → ℤ) (τ : J → ℤ) (f : FactorCell → J)
    (h : ∀ i, τ (f i) = eval ρ (x.store i)) (i : Fin 3) :
    (Fraction.load (fun b => var (f (i,b)))).value τ = (x.part i).value ρ := by
  unfold Fraction.load
  rw [Fraction.value_make]
  · simp only [eval_var,h,store,Fraction.fields,Bool.false_eq_true,ite_false,ite_true]
    rfl
  · rw [eval_var,h]
    exact (x.part i).positive ρ

theorem restore_store (ρ : I → ℤ) (τ : J → ℤ) (f : FactorCell → J)
    (h : ∀ i, τ (f i) = eval ρ (x.store i)) :
    (restore f).read τ = x.read ρ := by
  simp only [restore,read]
  rw [x.restore_part ρ τ f h 0,x.restore_part ρ τ f h 1,x.restore_part ρ τ f h 2]
  rfl

theorem restore_width (f : FactorCell → I) : (restore f).width = 18 := rfl

def history (f : ℕ → PolarExpr I) : ℕ → PolarExpr I
  | 0 => scalar 1
  | n+1 => (history f n).combine (f n)

end PolarExpr
end CoulombDynamics.Leaf
