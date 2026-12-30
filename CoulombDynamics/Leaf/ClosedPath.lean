module

public import CoulombDynamics.Leaf.OpenPath

/-!
# Closing the inverse and low-pass paths

The inverse path includes the final band and signed division. The
low-pass path instead reserves those wires as unused. Both have
one uniformly shaped stage per edge.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

variable {n m g J k : ℕ} {σ : Type*} {D κ : ℝ}
  (p : Parameters) (S : Charges σ) (hm : 1 ≤ m) (hκ : 4 ≤ κ * p.side^2)
  (hD : 1 ≤ D) (hJ : 1 ≤ J) (hc : Covers (energy κ : Config n m g → ℝ) D J)

def closeInverse {X : Op n m g} (B : ∀ u, OpenPath m J k (energy κ) D X u) :
    Scaled (Config n m g) (ChainCoins m J (k+1))
      ((rate m J D)^(k+1)) (invGap (energy κ) D X) := by
  letI : NeZero J := ⟨by omega⟩
  have ha := openCost_pos hJ hD m k
  have hr := rate_pos hJ hD m
  let Z (i : ℕ) := bandInv (energy κ) (radius D (bandScale i)) X
  let F (i : Fin J) : Scaled (Config n m g) (OpenCoins m J k)
      (openCost m J D k / D^2) (Z i.val) :=
    ((B i).band (band_radius_pos hD i)).relax
      (div_nonneg (mul_nonneg ha.le (rise_pos i).le) (band_radius_pos hD i).le)
      (endCost_le hJ hD m k i) (by positivity)
  let R := Scaled.binarySelect F (Equiv.refl _) hJ (binarySize_ge _)
  let M := (R.unused (Fin 2)).rename (closeStage m J k)
  refine (M.relax (by positivity) (inverseCost_le hJ hD m k) (by positivity)).cast rfl ?_
  rw [inverse_bands hc]
  exact Fin.sum_univ_eq_sum_range Z J

def closeLow {X : Op n m g} (B : OpenPath m J k (energy κ) D X 0) :
    Scaled (Config n m g) (ChainCoins m J (k+1))
      (D^2 * (rate m J D)^(k+1)) (low (energy κ) D X) := by
  have ha := openCost_pos hJ hD m k
  have hr := rate_pos hJ hD m
  have hz := rise_pos 0
  have hd : D^2 ≤ 2 * radius D (bandScale 0) := by
    rw [bandScale, dyadic_radius, pow_zero, mul_one]
    nlinarith [_root_.sq_nonneg D]
  let R := (B.shrink hd).unused (Band J)
  let M := (R.unused (Fin 2)).rename (closeStage m J k)
  exact M.relax (by positivity) (retainedCost_le hJ hD m k) (by positivity)

def inversePath (k : ℕ) (w : Assignment (Label n σ) (k+1)) :
    Scaled (Config n m g) (ChainCoins m J (k+1))
      ((rate m J D)^(k+1)) (inverseTable p S κ D k w) :=
  closeInverse hD hJ hc (rawPath p S hm hκ hD hJ hc k w)

def lowPath (k : ℕ) (w : Assignment (Label n σ) (k+1)) :
    Scaled (Config n m g) (ChainCoins m J (k+1))
      (D^2 * (rate m J D)^(k+1)) (lowTable p S κ D k w) :=
  closeLow hD hJ (rawPath p S hm hκ hD hJ hc k w 0)

end CoulombDynamics.Leaf
