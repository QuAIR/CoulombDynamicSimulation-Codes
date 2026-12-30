module

public import CoulombDynamics.Leaf.ImpactExpr

/-!
# Wiring fixed rational and collision expressions

A rational pair is stored with the numerator in field false. Its
positive denominator is preserved by substitution and register reads.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Leaf.Expr

variable {I J : Type} {t : ℕ}

def Natural.plug (p : I → Expr J) (x : Natural I) : Natural J :=
  ⟨Expr.plug p x.term,fun r => by rw [Expr.eval_plug]; exact x.nonneg _⟩

@[simp] theorem Natural.value_plug (r : J → ℤ) (p : I → Expr J) (x : Natural I) :
    (x.plug p).value r = x.value (Expr.transfer p r) := by
  simp only [Natural.value,Natural.plug,Expr.eval_plug]
  rfl

def Fraction.fields (x : Fraction I) (b : Bool) : Expr I := if b then x.den else x.num

def Fraction.load (p : Bool → Expr I) : Fraction I := Fraction.make (p false) (p true)

theorem Fraction.fields_weight (x : Fraction I) (b : Bool) : (x.fields b).weight ≤ x.width := by
  cases b <;> simp [fields,width]

theorem Fraction.value_load (r : I → ℤ) (x : Fraction I) :
    (Fraction.load x.fields).value r = x.value r := by
  unfold load
  rw [Fraction.value_make _ (show 0 < eval r (x.fields true) from x.positive r)]
  rfl

theorem Fraction.load_transfer (p : J → Expr I) (f : Bool → J) (r : I → ℤ)
    (x : Fraction I) (h : ∀ b, p (f b) = x.fields b) :
    (Fraction.load (fun b => var (f b))).value (Expr.transfer p r) = x.value r := by
  unfold load
  rw [Fraction.value_make]
  · simp only [eval_var,Expr.transfer,h,fields,Bool.false_eq_true,ite_false,ite_true]
    rfl
  · simp only [eval_var,Expr.transfer,h,fields,ite_true]
    exact x.positive _

theorem Fraction.width_plug (p : I → Expr J) (x : Fraction I) (ht : ∀ i, (p i).weight ≤ t) :
    (x.plug p).width ≤ (t+1)*x.width := by
  rw [width,width,Nat.mul_add]
  exact Nat.add_le_add (weight_plug p ht x.num) (weight_plug p ht x.den)

theorem PolarExpr.width_plug (p : I → Expr J) (x : PolarExpr I) (ht : ∀ i, (p i).weight ≤ t) :
    (x.plug p).width ≤ (t+1)*x.width := by
  simp only [PolarExpr.width,PolarExpr.plug,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Fraction.width_plug _ _ ht)
    (Fraction.width_plug _ _ ht)) (Fraction.width_plug _ _ ht)

def ImpactExpr.plug (p : I → Expr J) (x : ImpactExpr I) : ImpactExpr J :=
  ⟨fun i => Expr.plug p (x.shift i),x.index.plug p,x.polar.plug p⟩

def ImpactExpr.width (x : ImpactExpr I) :=
  Expr.span x.shift + x.index.term.weight + x.polar.width

theorem ImpactExpr.width_plug (p : I → Expr J) (x : ImpactExpr I) (ht : ∀ i, (p i).weight ≤ t) :
    (x.plug p).width ≤ (t+1)*x.width := by
  simp only [ImpactExpr.width,ImpactExpr.plug,Nat.mul_add]
  refine Nat.add_le_add (Nat.add_le_add ?_ (weight_plug p ht _)) (PolarExpr.width_plug _ _ ht)
  exact Finset.sup_le (fun i _ => plug_bound p ht x.shift i)

theorem ImpactExpr.matches_plug {m : ℕ} (p : I → Expr J) (x : ImpactExpr I)
    (r : J → ℤ) (a : Impact m) :
    (x.plug p).Matches r a ↔ x.Matches (Expr.transfer p r) a := by
  have he : XYZ.read r (fun i => Expr.plug p (x.shift i)) = XYZ.read (Expr.transfer p r) x.shift := by
    funext i
    rw [XYZ.read,eval_plug]
    rfl
  simp only [ImpactExpr.Matches,ImpactExpr.plug,he,Natural.value_plug,PolarExpr.read_plug]
  rfl

end CoulombDynamics.Leaf
