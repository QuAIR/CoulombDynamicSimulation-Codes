module

public import CoulombDynamics.Leaf.DyadicBands

/-!
# Paths with a pending terminal band

A head address contains a dyadic band, the commutator direction and a
transfer address. Addresses are kept even for different paths sharing
both endpoints. No intermediate address is discarded.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

abbrev Band (J : ℕ) := Fin (binarySize J)
abbrev Stage (m J : ℕ) := Band J × Fin 2 × TransferCoins m
abbrev OpenCoins (m J k : ℕ) := TransferCoins m × (Fin k → Stage m J)
abbrev ChainCoins (m J k : ℕ) := Fin k → Stage m J

def pushStage (m J k : ℕ) :
    Band J × Fin 2 × OpenCoins m J k × TransferCoins m ≃ OpenCoins m J (k+1) where
  toFun x := (x.2.2.1.1, Fin.cons (x.1,x.2.1,x.2.2.2) x.2.2.1.2)
  invFun y := ((y.2 0).1, (y.2 0).2.1, (y.1, Fin.tail y.2), (y.2 0).2.2)
  left_inv x := by simp
  right_inv y := by simp

def closeStage (m J k : ℕ) :
    Fin 2 × Band J × OpenCoins m J k ≃ ChainCoins m J (k+1) where
  toFun x := Fin.cons (x.2.1,x.1,x.2.2.1) x.2.2.2
  invFun y := ((y 0).2.1, (y 0).1, (y 0).2.2, Fin.tail y)
  left_inv x := by simp
  right_inv y := by simp

variable {n m g J k : ℕ} {σ : Type*} {D κ : ℝ}
  (p : Parameters) (S : Charges σ) (hm : 1 ≤ m) (hκ : 4 ≤ κ * p.side^2)
  (hD : 1 ≤ D) (hJ : 1 ≤ J) (hc : Covers (energy κ : Config n m g → ℝ) D J)

abbrev OpenPath (m J k : ℕ) {ι : Type*} [DecidableEq ι] (E : ι → ℝ) (D : ℝ)
    (X : Matrix ι ι ℂ) (v : ℕ) :=
  Scaled ι (OpenCoins m J k) (openCost m J D k * rise v)
    (pass E (2 * radius D (bandScale v)) X)

def startPath (J : ℕ) (e : Edge n σ) (v : ℕ) :
    OpenPath m J 0 (energy κ) D (collision p S e : Op n m g) v := by
  have hw := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num : (1 : ℝ) ≤ 2) hD) (rise_ge v)
  let M := (windowCollision (g := g) p S hκ hm hw e).lowShrink (rise_first D v)
  let A := (M.unused (Fin 0 → Stage m J)).rename (Equiv.prodComm _ _)
  exact A.cast (by unfold openCost contact; ring) rfl


def appendBand {X : Op n m g} {u : ℕ} (B : OpenPath m J k (energy κ) D X u)
    (e : Edge n σ) (v : ℕ) :
    Scaled (Config n m g) (Fin 2 × OpenCoins m J k × TransferCoins m) (stepCost m J D k v)
      (pass (energy κ) (2 * radius D (bandScale v))
        (bracket (bandInv (energy κ) (radius D (bandScale u)) X) (collision p S e))) := by
  let I := B.band (band_radius_pos hD u)
  have hw := window_ge_one hD (rise_ge u) (rise_ge v)
  let L := (windowCollision (g := g) p S hκ hm hw e).lowShrink (rise_window hD u v)
  let M := (I.bracket L).pass (energy κ) (2 * radius D (bandScale v))
  have h₁ := openCost_pos hJ hD m k
  have h₂ := rise_pos u
  have h₃ := band_radius_pos hD u
  have h₄ := bareScale_pos m
  have h₅ := zero_lt_one.trans_le hw
  refine (M.relax (by positivity) (stepCost_le hJ hD m k u v) (stepCost_pos hJ hD m k v)).cast
    rfl ?_
  exact (insert_window _ _ _ _ (bandScale_ge u) (bandScale_ge v)).symm

def appendPath {X : Op n m g} (B : ∀ u, OpenPath m J k (energy κ) D X u)
    (e : Edge n σ) (v : ℕ) :
    OpenPath m J (k+1) (energy κ) D (bracket (invGap (energy κ) D X) (collision p S e)) v := by
  letI : NeZero J := ⟨by omega⟩
  let Z (i : ℕ) := pass (energy κ) (2 * radius D (bandScale v))
    (bracket (bandInv (energy κ) (radius D (bandScale i)) X) (collision p S e))
  let F (i : Fin J) : Scaled (Config n m g) (Fin 2 × OpenCoins m J k × TransferCoins m)
      (stepCost m J D k v) (Z i.val) :=
    appendBand p S hm hκ hD hJ (B i.val) e v
  let A := Scaled.binarySelect F (Equiv.refl _) hJ (binarySize_ge _)
  refine (A.rename (pushStage m J k)).cast (stepCost_sum _ _ _ _ _) ?_
  rw [inverse_bands hc, bracket_sum_left, pass_sum]
  exact Fin.sum_univ_eq_sum_range Z J

def rawPath : (k : ℕ) → (w : Assignment (Label n σ) (k+1)) → (v : ℕ) →
    OpenPath m J k (energy κ) D (rawTable p S κ D k w : Op n m g) v
  | 0, w, v => startPath p S hm hκ hD J (w 0) v
  | k+1, w, v =>
    let t := (Fin.appendEquiv (k+1) 1).symm w
    appendPath p S hm hκ hD hJ hc (rawPath k t.1) (t.2 0) v

end CoulombDynamics.Leaf
