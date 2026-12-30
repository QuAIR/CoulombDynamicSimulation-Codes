module

public import CoulombDynamics.Leaf.Snapshot

/-!
# Integer formulas for kinetic postprocessing

A saved sum and the current sum determine the exact local energy
difference. A band retains both upper and lower endpoints with the
same strictness as the spectral decomposition.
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

namespace GapStep

def fixed (q : ℕ) (v : Fraction I) : Fraction (Wire I q) :=
  v.plug (fun i => var (.inl i))

def diff (i : Mark q) (κ : Fraction I) :=
  fixed q κ * Fraction.integer (measure I q - var (.inr (.inr (.inr i))))

def low (d v : Fraction I) : PolarExpr I :=
  PolarExpr.scalar ((Condition.leRat d.magnitude v).rat 1 0)

def band (d v : Fraction I) : PolarExpr I :=
  let pred := (Condition.leRat d.magnitude v).compl.both (Condition.leRat d.magnitude (2*v))
  PolarExpr.scalar (pred.rat d⁻¹ 0)

def phase (d v u : Fraction I) : PolarExpr I :=
  ⟨v⁻¹,v⁻¹*u*d,-1/2⟩

@[simp] theorem fixed_value (f : Fraction I) :
    (fixed q f).value (Sum.elim σ (store x r z)) = f.value σ := by
  simp [fixed]

theorem diff_value {y : Position q → Lattice} (i : Mark q) (κ : Fraction I)
    (hz : z i = quantity x) :
    (diff i κ).value (Sum.elim σ (store y r z)) = gap (κ.value σ) x y := by
  rw [diff,Fraction.value_mul,fixed_value,Fraction.value_integer,eval_sub,measure_eval,
    eval_var,Sum.elim_inr,store,hz,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    quantity_real,quantity_real,gap,mul_sub]

theorem low_read (ρ : I → ℤ) (d v : Fraction I) :
    (low d v).read ρ = Polar.scalar (clip (v.value ρ) (d.value ρ)) := by
  simp [low,clip]

theorem band_read (ρ : I → ℤ) (d v : Fraction I) :
    (band d v).read ρ = Polar.scalar (cut (v.value ρ) (d.value ρ)) := by
  simp [band,cut,not_le]

theorem phase_read (ρ : I → ℤ) (d v u : Fraction I) (p : Polar) :
    p.combine ((phase d v u).read ρ) = p.picture (d.value ρ) (v.value ρ) (u.value ρ) := by
  simp only [phase,PolarExpr.read,Fraction.value_mul,Fraction.value_inv,Fraction.value_div,
    Fraction.value_neg,Fraction.value_one,Fraction.value_2,Polar.picture,Polar.times,
    Polar.combine,Polar.phase,Polar.scalar]
  congr 1 <;> ring

theorem fixed_width (v : Fraction I) : (fixed q v).width ≤ 2*v.width :=
  Fraction.width_plug _ _ (t:=1) (fun _ => le_rfl)

theorem diff_width (i : Mark q) (κ : Fraction I) :
    (diff i κ).width ≤ 2*κ.width + measureCost q + 6 := by
  rw [diff,Fraction.width_mul,Fraction.width_integer,weight_sub,weight_var]
  have h := measure_weight I q
  have h' := fixed_width (q:=q) κ
  omega

theorem low_width (d v : Fraction I) :
    (low d v).width ≤ 2*(d.width+v.width)+26 := by
  simp only [low,PolarExpr.scalar,PolarExpr.width,Condition.rat,Condition.leRat,
    Fraction.width_select,Fraction.weight_ge,Fraction.width_magnitude,Fraction.width_zero,
    Fraction.width_one]
  omega

theorem band_width (d v : Fraction I) :
    (band d v).width ≤ 8*d.width+4*v.width+96 := by
  have ht : (2 : Fraction I).width = 3 := rfl
  have hi := d.width_inv
  simp only [band,PolarExpr.scalar,PolarExpr.width,Condition.rat,Condition.leRat,
    Condition.compl,Condition.both,Fraction.width_select,Fraction.weight_ge,
    Fraction.width_mul,Fraction.width_magnitude,Fraction.width_zero,choose,
    weight_branch,weight_one,Expr.weight_zero,ht]
  omega

theorem phase_width (d v u : Fraction I) :
    (phase d v u).width ≤ d.width + 8*v.width+u.width+76 := by
  have ht : (2 : Fraction I).width = 3 := rfl
  have hi := v.width_inv
  have hd := Fraction.width_div (-1:Fraction I) 2
  simp only [phase,PolarExpr.width,Fraction.width_mul,Fraction.width_neg,
    Fraction.width_one,ht] at hd ⊢
  omega

end GapStep
end Walk
end CoulombDynamics.Leaf
