module

public import CoulombDynamics.Leaf.SlotExpr

/-!
# Branch-correct integer outputs for a local collision

Each output field is computed by an explicit integer expression. The
zero branch returns the input address and leaves both records fixed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model CoulombDynamics.Uniform

structure ImpactExpr (I : Type) where
  shift : XYZ.Vec I
  index : Natural I
  polar : PolarExpr I

def ImpactExpr.Matches {I : Type} {m : ℕ} (a : ImpactExpr I) (ρ : I → ℤ) (y : Impact m) :=
  XYZ.read ρ a.shift = y.shift ∧ a.index.value ρ = y.index.val ∧ a.polar.read ρ = y.polar

namespace SlotExpr

variable {I : Type} {m : ℕ} (x : SlotExpr I)

def score (z : PolarExpr I) :=
  (z.times (PolarExpr.gain x.capacity x.count)).times (PolarExpr.gain x.width x.shells)

def impact (z : PolarExpr I) : ImpactExpr I where
  shift i := x.valid.int (x.transfer i) 0
  index := x.valid.nat (x.back % x.capacity) x.slot
  polar := x.valid.polar (x.score z) (PolarExpr.scalar 0)

def run (inv β c : Fraction I) (y : Fin 3 → Fraction I) :=
  x.impact (PolarExpr.flux inv β c y x.transfer)

namespace Aligned

variable {x : SlotExpr I} {ρ : I → ℤ} {t : TransferCoins m}
  (h : x.Aligned ρ t) {z : PolarExpr I} {f : Lattice → Polar}

include h in
theorem score (hz : z.read ρ = f (XYZ.read ρ x.transfer)) :
    (x.score z).read ρ =
      (x.geometry.read ρ).score (x.bound.value ρ) (decide (x.filtering.holds ρ)) t f := by
  simp only [SlotExpr.score,PolarExpr.read_times,PolarExpr.gain_value,h.capacity,h.width,h.count,
    h.shells,hz,h.transfer,Geometry.score]

include h in
theorem impact (hz : z.read ρ = f (XYZ.read ρ x.transfer)) :
    (x.impact z).Matches ρ
      ((x.geometry.read ρ).impact (x.κ.value ρ) (x.w.value ρ) (x.bound.value ρ)
        (decide (x.filtering.holds ρ)) f t) := by
  classical
  simp only [ImpactExpr.Matches,SlotExpr.impact,Condition.value_nat,Condition.read_polar,
    Natural.value_mod,h.capacity,h.slot,h.back,h.score hz,PolarExpr.read_scalar,Fraction.value_zero,
    Geometry.impact]
  by_cases hv : x.valid.holds ρ
  · rw [ite_eq_left (h.valid.mp hv),ite_eq_left hv,ite_eq_left hv]
    refine ⟨?_,rfl,rfl⟩
    funext i
    simp only [XYZ.read,Condition.eval_int,ite_eq_left hv]
    exact congrFun h.transfer i
  · rw [ite_eq_right (mt h.valid.mpr hv),ite_eq_right hv,ite_eq_right hv]
    refine ⟨?_,rfl,rfl⟩
    funext i
    simp [XYZ.read,hv,Impact.skip]

include h in
theorem run (inv β c : Fraction I) (y : Fin 3 → Fraction I)
    (s : ℕ) (hi : inv.value ρ = (invPiSample s).down) :
    (x.run inv β c y).Matches ρ
      ((x.geometry.read ρ).impact (x.κ.value ρ) (x.w.value ρ) (x.bound.value ρ)
        (decide (x.filtering.holds ρ)) (Polar.flux s (β.value ρ) (c.value ρ)
          (fun i => (y i).value ρ)) t) :=
  h.impact (PolarExpr.flux_value ρ inv β c y _ s hi)

end Aligned
end SlotExpr
end CoulombDynamics.Leaf
