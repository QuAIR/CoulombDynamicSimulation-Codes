module

public import CoulombDynamics.Leaf.PolarSize

/-!
# Register substitution in fixed arithmetic expressions

Fixed-dimensional arithmetic may be instantiated on different register
layouts. Its cost is multiplied by the largest size of a supplied field.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


namespace Expr

variable {I J K : Type}

def plug (p : I → Expr J) : Expr I → Expr J
  | .var i => p i
  | .lit z => lit z
  | .neg x => .neg (plug p x)
  | .root x => .root (plug p x)
  | .add x y => .add (plug p x) (plug p y)
  | .mul x y => .mul (plug p x) (plug p y)
  | .quot x y => .quot (plug p x) (plug p y)
  | .branch x y u v => .branch (plug p x) (plug p y) (plug p u) (plug p v)

@[simp] theorem eval_plug (r : J → ℤ) (p : I → Expr J) (e : Expr I) :
    eval r (plug p e) = eval (fun i => eval r (p i)) e := by
  induction e <;> simp_all only [plug,eval]

theorem weight_plug (p : I → Expr J) {t : ℕ} (ht : ∀ i, (p i).weight ≤ t) (e : Expr I) :
    (plug p e).weight ≤ (t+1)*e.weight := by
  induction e with
  | var i => simp only [plug,weight,Nat.mul_one]; exact (ht i).trans (by omega)
  | lit z =>
    simp only [plug,weight]
    exact Nat.le_mul_of_pos_left _ (by omega)
  | neg _ h | root _ h =>
    simp only [plug,weight,Nat.mul_add,Nat.mul_one]
    omega
  | add _ _ h k | mul _ _ h k | quot _ _ h k =>
    simp only [plug,weight,Nat.mul_add,Nat.mul_one]
    omega
  | branch _ _ _ _ h k u v =>
    simp only [plug,weight,Nat.mul_add,Nat.mul_one]
    omega

def span [Fintype I] (p : I → Expr J) := Finset.univ.sup fun i => (p i).weight

theorem le_span [Fintype I] (p : I → Expr J) (i : I) : (p i).weight ≤ span p :=
  Finset.le_sup (f:=fun i => (p i).weight) (Finset.mem_univ i)

theorem plug_bound [Fintype K] (p : I → Expr J) {t : ℕ} (ht : ∀ i, (p i).weight ≤ t)
    (f : K → Expr I) (j : K) :
    (plug p (f j)).weight ≤ (t+1)*span f :=
  (weight_plug p ht _).trans (Nat.mul_le_mul_left _ (le_span f j))

end Expr

def Fraction.plug {I J : Type} (p : I → Expr J) (x : Fraction I) : Fraction J :=
  ⟨Expr.plug p x.num,Expr.plug p x.den,fun r => by rw [Expr.eval_plug]; exact x.positive _⟩

@[simp] theorem Fraction.value_plug {I J : Type} (r : J → ℤ) (p : I → Expr J) (x : Fraction I) :
    Fraction.value r (x.plug p) = Fraction.value (fun i => Expr.eval r (p i)) x := by
  simp only [Fraction.value,Fraction.plug,Expr.eval_plug]

def PolarExpr.plug {I J : Type} (p : I → Expr J) (x : PolarExpr I) : PolarExpr J :=
  ⟨x.scale.plug p,x.radians.plug p,x.turns.plug p⟩

@[simp] theorem PolarExpr.read_plug {I J : Type} (r : J → ℤ) (p : I → Expr J) (x : PolarExpr I) :
    PolarExpr.read r (x.plug p) = PolarExpr.read (fun i => Expr.eval r (p i)) x := by
  simp only [PolarExpr.read,PolarExpr.plug,Fraction.value_plug]

end CoulombDynamics.Leaf
