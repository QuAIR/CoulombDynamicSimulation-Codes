module

public import CoulombDynamics.Leaf.Coordinates
public import CoulombDynamics.Leaf.TraceBand

/-!
# Rational instructions for polar products

The instructions keep the free phase and the multiple of pi separate.
The final ticket generation performs the only phase reduction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Uniform

namespace PolarExpr

variable {I : Type}

def scalar (t : Fraction I) : PolarExpr I := ⟨t,0,0⟩
def phase (x y : Fraction I) : PolarExpr I := ⟨1,x,y⟩

def combine (p q : PolarExpr I) : PolarExpr I :=
  ⟨p.scale*q.scale,p.radians+q.radians,p.turns+q.turns⟩

def times (p : PolarExpr I) (x : Fraction I) : PolarExpr I :=
  ⟨x*p.scale,p.radians,p.turns⟩

def gain (x y : Natural I) : Fraction I := x.fraction / (x/y).fraction

def passing (p : PolarExpr I) (d r : Fraction I) :=
  (Condition.leRat d.magnitude r).polar p (scalar 0)

def divideBand (p : PolarExpr I) (d r : Fraction I) :=
  ((Condition.leRat d.magnitude r).compl.both (Condition.leRat d.magnitude (2*r))).polar
    (p.times d⁻¹) (scalar 0)

def picture (p : PolarExpr I) (z d t : Fraction I) : PolarExpr I :=
  ⟨d⁻¹*p.scale,d⁻¹*t*z+p.radians,-1/2+p.turns⟩

def dot (v : XYZ.Vec I) (y : Fin 3 → Fraction I) : Fraction I :=
  Fraction.integer (v 0)*y 0 + Fraction.integer (v 1)*y 1 + Fraction.integer (v 2)*y 2

def flux (inv β c : Fraction I) (y : Fin 3 → Fraction I) (v : XYZ.Vec I) : PolarExpr I :=
  ⟨inv*β*c / Fraction.integer (XYZ.square v),0,-2*dot v y⟩

variable (ρ : I → ℤ) (p q : PolarExpr I) (x y : Fraction I)

@[simp] theorem read_scalar : read ρ (scalar x) = Polar.scalar (x.value ρ) := by
  simp [read,scalar,Polar.scalar]

@[simp] theorem read_phase : read ρ (phase x y) = Polar.phase (x.value ρ) (y.value ρ) := by
  simp [read,phase,Polar.phase]

@[simp] theorem read_combine : read ρ (combine p q) = (read ρ p).combine (read ρ q) := by
  simp [read,combine,Polar.combine]

@[simp] theorem read_times : read ρ (times p x) = (read ρ p).times (x.value ρ) := by
  simp [read,times,Polar.times,Polar.combine,Polar.scalar]

@[simp] theorem gain_value (x y : Natural I) :
    Fraction.value ρ (gain x y) = Leaf.gain (x.value ρ) (y.value ρ) := by
  simp [gain,Leaf.gain]

@[simp] theorem read_passing :
    read ρ (passing p x y) = (read ρ p).passing (x.value ρ) (y.value ρ) := by
  simp [passing,Polar.passing]

@[simp] theorem read_divide :
    read ρ (divideBand p x y) = (read ρ p).divideBand (x.value ρ) (y.value ρ) := by
  simp [divideBand,Polar.divideBand]

@[simp] theorem read_picture (t : Fraction I) :
    read ρ (picture p x y t) = (read ρ p).picture (x.value ρ) (y.value ρ) (t.value ρ) := by
  simp [picture,read,Polar.picture,Polar.combine,Polar.phase,Polar.times,Polar.scalar]

theorem dot_value (v : XYZ.Vec I) (y : Fin 3 → Fraction I) :
    Fraction.value ρ (dot v y) = ∑ k, (XYZ.read ρ v k:ℝ)*(y k).value ρ := by
  simp [dot,XYZ.read,Fin.sum_univ_three]

theorem flux_value (inv β c : Fraction I) (y : Fin 3 → Fraction I) (v : XYZ.Vec I)
    (s : ℕ) (hi : inv.value ρ = (invPiSample s).down) :
    read ρ (flux inv β c y v) =
      Polar.flux s (β.value ρ) (c.value ρ) (fun k => (y k).value ρ) (XYZ.read ρ v) := by
  simp only [read,flux,Fraction.value_div,Fraction.value_mul,hi,XYZ.square_value,
    Fraction.value_zero,Fraction.value_neg,Fraction.value_2,dot_value,Polar.flux]

end PolarExpr
end CoulombDynamics.Leaf
