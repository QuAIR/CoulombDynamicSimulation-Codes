module

public import CoulombDynamics.Partition.Padding
public import CoulombDynamics.Partition.LeafKeyCost
public import CoulombDynamics.Execution.Polynomial

/-!
# Fixed cost polynomials for word operations and the double sort
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.RatesPoly

open Execution Window ColorWord Overhead

def width : Overhead := 2^20 * input^5

def record : Overhead := 64*(input+1)

def word (w : Overhead) := 32*w^3 + 256*w^2 + 256*w + 64

def keys (w : Overhead) := 300*w + (2*w)^2 + 10*word (2*w) + 100

def wide (k w : Overhead) := w+1+(k+1)

def space (k w d : Overhead) :=
  let a := wide k w
  let b := a + d + (k+1)^2 * (13*a^2 + 72*a + 9)
  w+1+d+(b+b)

def stages (k w d : Overhead) :=
  let a := wide k w
  let r := (k+1)^2 * (26*a^2 + 144*a + 15 + 15*(a+d))
  4*a + 3*(d+1) + (r+r)

def transfer (k w d : Overhead) :=
  8*(space k w d+1) + (stages k w d + 3*(d+1) + stages k w d)

variable {H Q m g : ℕ}

theorem width_bound (hQ : 4 ≤ Q) (h : Q ≤ H) : leafWidth Q ≤ width H :=
  (leafWidth_bound hQ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem word_bound {w : Overhead} {v : ℕ} (h : v ≤ w H) : Natural.fee v ≤ word w H :=
  Natural.fee_mono h

theorem keys_bound {w : Overhead} {v : ℕ} (h : v ≤ w H) : LeafKey.cost v ≤ keys w H := by
  change LeafKey.cost v ≤ LeafKey.cost (w H)
  unfold LeafKey.cost Natural.fee
  gcongr

theorem transfer_bound {k w d : Overhead} {i j r : ℕ}
    (hk : i ≤ k H) (hw : j ≤ w H) (hd : r ≤ d H) :
    Transit.cost i j r ≤ transfer k w d H := by
  change Transit.cost i j r ≤ Transit.cost (k H) (w H) (d H)
  unfold Transit.cost Exchange.space Exchange.cost Exchange.stageCost Exchange.sortCost
    Exchange.bankSpace Workspace.Routing.switchCost Exchange.wide
  gcongr

end CoulombDynamics.Partition.RatesPoly