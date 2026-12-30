module

public import CoulombDynamics.Leaf.Decorated

/-!
# Uniform circuits of path choices for the conjugated terms

Every numerator in a homogeneous average consumes one register of
binary choices. Dummy registers remain unchanged when the recursively
chosen degree is smaller than the remaining capacity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

variable {ι β : Type*} [DecidableEq ι] [Fintype ι] {m J q d k : ℕ} {a D : ℝ}

def Insertions.average (hd : d ≤ q)
    {F : ℕ → Table β ι k} (B : ∀ j, j ≤ d → Insertions m J q D a d (F j)) :
    Insertions m J q D a (d+1) (averageTable d F) := by
  intro w
  let P := Scaled.chooseControl (Z := fun i => F i w) hd
    (fun i => B i (Nat.le_of_lt_succ i.isLt) w)
  exact P.cast (by unfold insertionCost; rw [pow_succ]; ring) rfl

variable {K : (j : ℕ) → Table β ι (j+1)}
  (H : ∀ j w, Scaled ι (ChainCoins m J (j+1)) (a^(j+1)) (K j w))
  (ha : 0 < a) (hD : 0 < D)

/-- Explicit recursion with the same table order as the conjugation integral. -/
def adInsertions (d : ℕ) (hd : d ≤ q) {k : ℕ} {F : Table β ι k}
    (B : TablePath m J D a F) : Insertions m J q D a d (adTable K d F) := by
  induction d using Nat.strongRecOn generalizing k with
  | ind d ih =>
    cases d with
    | zero =>
      rw [adTable]
      exact Insertions.cast (TablePath.begin q B) (Nat.zero_add k).symm
    | succ d =>
      rw [adTable]
      apply Insertions.average (Nat.le_of_succ_le hd)
      intro j hj
      rw [dite_eq_left hj]
      have he : d - j + (j + 1 + k) = d + 1 + k := by omega
      let R := ih (d-j) (by omega) (by omega) (TablePath.combine (H j) B ha hD)
      exact Insertions.extend (Insertions.cast R he) (by omega) ha hD

def centerInsertions {Y : (j : ℕ) → Table β ι (j+1)}
    (L : ∀ j w, Scaled ι (ChainCoins m J (j+1)) (D^2 * a^(j+1)) (Y j w))
    (d : ℕ) (hd : d ≤ q) :
    Insertions m J q D a (d+1) (centerTable K Y d) := by
  unfold centerTable
  apply Insertions.average hd
  intro j hj
  rw [dite_eq_left hj]
  have he : d-j+(j+1) = d+1 := by omega
  let B : TablePath m J D a (Y j) := fun w =>
    (L j w).tag.relax (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (by linarith) _) (_root_.sq_nonneg _))
      (by positivity)
  let R := adInsertions H ha hD (d-j) (by omega : d-j ≤ q) B
  exact Insertions.extend (Insertions.cast R he) (by omega) ha hD

open CoulombDynamics.Model

variable {n g : ℕ} {σ : Type*} {κ : ℝ}
  (p : Parameters) (S : Charges σ) (hm : 1 ≤ m) (hκ : 4 ≤ κ * p.side^2)
  (hD' : 1 ≤ D) (hJ : 1 ≤ J) (hc : Covers (energy κ : Config n m g → ℝ) D J)

abbrev Coins (m J q k : ℕ) := Syntax m J q k k

def centerPath (d : ℕ) (hd : d ≤ q) (w : Assignment (Label n σ) (d+1)) :
    Scaled (Config n m g) (Coins m J q (d+1))
      (D^2 * (4 * rate m J D)^(d+1))
      (centerTable (inverseTable p S κ D) (lowTable p S κ D) d w) := by
  let P := centerInsertions (inversePath p S hm hκ hD' hJ hc) (rate_pos hJ hD' m)
    (zero_lt_one.trans_le hD') (lowPath p S hm hκ hD' hJ hc) d hd w
  refine P.cast ?_ rfl
  unfold insertionCost
  rw [← mul_assoc, mul_comm _ (D^2), mul_assoc, ← mul_pow]
  ring

def rotationPath (q d : ℕ) (w : Assignment (Label n σ) (d+1)) :
    Scaled (Config n m g) (Coins m J q (d+1))
      ((4 * rate m J D)^(d+1)) (inverseTable p S κ D d w) := by
  have ha := rate_pos hJ hD' m
  let P := (inversePath p S hm hκ hD' hJ hc d w).tag.unused (Controls q (d+1))
  exact P.relax (by positivity) (pow_le_pow_left₀ ha.le (by linarith) _) (by positivity)

end CoulombDynamics.Leaf
