module

public import CoulombDynamics.Leaf.GeometryExpr

/-!
# A common integer layout for collision attempts

A shell has two address fields. The shell radius is supplied by a
bounded power-of-two lookup. The remaining calculations use only a
fixed number of signed arithmetic expressions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model CoulombDynamics.Frame

structure SlotExpr (I : Type) where
  geometry : GeometryExpr I
  cutoff : Natural I
  shells : Natural I
  width : Natural I
  capacity : Natural I
  shell : Natural I
  slot : Natural I
  radius : Natural I
  filtering : Condition I
  κ : Fraction I
  w : Fraction I
  bound : Fraction I

namespace SlotExpr

variable {I : Type} {m : ℕ} (x : SlotExpr I)

def narrow := x.filtering.both (Condition.leRat (x.radius.fraction*x.radius.fraction) x.bound).compl
def count := SlotFields.count x.narrow x.radius x.bound
def transfer := SlotFields.decode x.narrow x.radius x.bound x.geometry.axis (x.slot % x.count)
def valid :=
  let key := SlotFields.encode x.narrow x.radius x.bound x.geometry.axis x.transfer
  (Condition.fresh x.shells x.width x.shell).both
    ((Condition.fresh x.count x.capacity x.slot).both
      ((x.geometry.test x.cutoff x.radius x.κ x.w x.transfer).both
        (Condition.eqNat key (x.slot % x.count))))

def back :=
  let key := SlotFields.encode x.narrow x.radius x.bound (XYZ.out x.geometry.axis x.transfer)
    (XYZ.neg x.transfer)
  key + x.count * (x.slot / x.count)

structure Aligned (ρ : I → ℤ) (t : TransferCoins m) : Prop where
  cutoff : x.cutoff.value ρ = m
  shells : x.shells.value ρ = shellCount (2*m)
  width : x.width.value ρ = binarySize (shellCount (2*m))
  capacity : x.capacity.value ρ = Leaf.capacity m
  shell : x.shell.value ρ = t.1.val
  slot : x.slot.value ρ = t.2.val
  radius : x.radius.value ρ = Geometry.radius t

namespace Aligned

variable {x : SlotExpr I} {ρ : I → ℤ} {t : TransferCoins m} (h : x.Aligned ρ t)

include h in
theorem narrow :
    decide (x.narrow.holds ρ) =
      Geometry.narrow (x.bound.value ρ) (decide (x.filtering.holds ρ)) t := by
  simp [SlotExpr.narrow,Geometry.narrow,h.radius,pow_two]

include h in
theorem count :
    x.count.value ρ =
      Geometry.count (x.bound.value ρ) (decide (x.filtering.holds ρ)) t := by
  rw [SlotExpr.count,SlotFields.count_value,h.narrow,h.radius]
  rfl

include h in
theorem transfer :
    XYZ.read ρ x.transfer =
      (x.geometry.read ρ).transfer (x.bound.value ρ) (decide (x.filtering.holds ρ)) t := by
  rw [SlotExpr.transfer,SlotFields.decode_value,h.narrow,h.radius,GeometryExpr.axis_value,
    Natural.value_mod,h.slot,h.count]
  rfl

include h in
theorem valid :
    x.valid.holds ρ ↔
      (x.geometry.read ρ).valid (x.κ.value ρ) (x.w.value ρ) (x.bound.value ρ)
        (decide (x.filtering.holds ρ)) t := by
  simp only [SlotExpr.valid,Condition.holds_both,Condition.holds_fresh,Condition.holds_eqNat,
    GeometryExpr.test_value,SlotFields.encode_value,h.cutoff,h.shells,h.width,h.capacity,
    h.shell,h.slot,h.radius,h.narrow,h.count,h.transfer,GeometryExpr.axis_value,Natural.value_mod]
  rfl

include h in
theorem back :
    x.back.value ρ =
      (x.geometry.read ρ).back (x.bound.value ρ) (decide (x.filtering.holds ρ)) t := by
  simp only [SlotExpr.back,Natural.value_add,Natural.value_mul,Natural.value_div,
    SlotFields.encode_value,h.radius,h.narrow,h.count,h.slot,XYZ.read_neg,XYZ.read_out,
    GeometryExpr.axis_value,h.transfer]
  rfl

end Aligned
end SlotExpr
end CoulombDynamics.Leaf
