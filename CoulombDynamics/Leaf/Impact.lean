module

public import CoulombDynamics.Leaf.Geometry
public import CoulombDynamics.Leaf.TraceShell

/-!
# Local arithmetic for one collision attempt

The incoming shell and address are decoded once. All failed tests
return the original records with zero amplitude. On success the reverse
address is formed from the doubled output coordinate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model Slots

variable {n m g s : ℕ}

structure Impact (m : ℕ) where
  shift : Lattice
  index : Fin (capacity m)
  polar : Polar

def Impact.skip (t : TransferCoins m) : Impact m := ⟨0,t.2,Polar.scalar 0⟩

def Impact.answer (a : Impact m) (d : Kick n) (x : Config n m g) (t : TransferCoins m) :
    Answer (Config n m g) (TransferCoins m) :=
  ⟨updated (d.delta a.shift) x,(t.1,a.index),a.polar⟩

namespace Geometry

def radius (t : TransferCoins m) : ℕ := 2^(t.1.val % shellCount (2*m))

def narrow (B : ℝ) (filtering : Bool) (t : TransferCoins m) : Bool :=
  filtering && decide (B < (radius t:ℝ)^2)

def count (B : ℝ) (filtering : Bool) (t : TransferCoins m) :=
  SlotMath.count (narrow B filtering t) (radius t) B

def transfer (a : Geometry) (B : ℝ) (filtering : Bool) (t : TransferCoins m) :=
  SlotMath.decode (narrow B filtering t) (radius t) B a.axis (t.2.val % count B filtering t)

def valid (a : Geometry) (κ w B : ℝ) (filtering : Bool) (t : TransferCoins m) :=
  let k := count B filtering t
  let v := a.transfer B filtering t
  fresh (shellCount (2*m)) (binarySize (shellCount (2*m))) t.1.val ∧
    fresh k (capacity m) t.2.val ∧ a.test m (radius t) κ w v ∧
    SlotMath.encode (narrow B filtering t) (radius t) B a.axis v = t.2.val % k

def back (a : Geometry) (B : ℝ) (filtering : Bool) (t : TransferCoins m) :=
  let k := count B filtering t
  let v := a.transfer B filtering t
  SlotMath.encode (narrow B filtering t) (radius t) B (relativeOut a.axis v) (-v) +
    k * (t.2.val / k)

def score (a : Geometry) (B : ℝ) (filtering : Bool) (t : TransferCoins m)
    (z : Lattice → Polar) :=
  let J := shellCount (2*m)
  ((z (a.transfer B filtering t)).times (gain (capacity m) (count B filtering t))).times
    (gain (binarySize J) J)

def impact (a : Geometry) (κ w B : ℝ) (filtering : Bool) (z : Lattice → Polar)
    (t : TransferCoins m) : Impact m :=
  open Classical in
  if a.valid κ w B filtering t then
    ⟨a.transfer B filtering t,digit (NeZero.pos _) (a.back B filtering t),a.score B filtering t z⟩
  else Impact.skip t

theorem shift_fits (a : Geometry) (κ w B : ℝ) (filtering : Bool)
    (z : Lattice → Polar) (t : TransferCoins m) :
    (a.impact κ w B filtering z t).shift = 0 ∨
      a.test m (radius t) κ w (a.impact κ w B filtering z t).shift := by
  unfold impact
  split
  next h => exact .inr h.2.2.1
  · exact .inl rfl

end Geometry
end CoulombDynamics.Leaf
