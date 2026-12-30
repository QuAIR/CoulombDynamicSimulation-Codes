module

public import CoulombDynamics.Workspace.Borrow.Boundary

/-!
# Separating linear costs from the precision overhead

All appearances of the window length are linear. These inequalities
include address rescans, selector logic and both inverse passes.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Bounds

open Execution Overhead CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
set_option maxHeartbeats 1600000

variable {n S a h N C L : ℕ}

theorem block_scale (hn : 1 ≤ n) (hs : S ≤ n) (m w v r : ℕ) :
    Block.blockCost S m w v r ≤ n * Block.blockCost 1 m w v r := by
  unfold Block.blockCost
  calc
    _ ≤ 2*(r*n*Routing.tickCost m w + w*(n*(4*1+2)+30*n*v)) +
          (2*(w*n*Routing.fuseCost m w v) + n*(4*m+2+5*v)) := by
      have : 4*1+2 ≤ n*(4*1+2) := Nat.le_mul_of_pos_left _ hn
      gcongr
    _ = _ := by ring

theorem loader_scale (hn : 1 ≤ n) (hs : S ≤ n) (B t l w c : ℕ) :
    Loader.cost S B t l w c ≤ n * Loader.cost 1 B t l w c := by
  unfold Loader.cost
  calc
    _ ≤ B * (n*Block.blockCost 1 t w (13+17*w) B) +
        n*(13+17*w)*(4*l+2+5) + 3*n*(4*rowCost w+2+5*(3*c)) := by
      have := block_scale hn hs t w (13+17*w) B
      gcongr
    _ = _ := by ring

theorem meter_scale (hh : h ≤ n) (hN : N ≤ C*n) (b x t w c : ℕ) :
    meterCost n h N b x t w c ≤ n * meterCost 2 1 C b x t w c := by
  unfold meterCost callOverhead
  calc
    _ ≤ 2*(b*((C*n)*Routing.tickCost x w)) + (2*(w*n*Routing.fuseCost t w (2*c)) +
        2*(n*(125*c^2+86*c+4))) := by
      have : n/2 ≤ n := Nat.div_le_self _ _
      gcongr
    _ = _ := by norm_num; ring

def reversal (x w d : Overhead) : Overhead :=
  2*(w*(4*endControl x w+2+30*d)) + 2*(4*endControl x w+2+15*d)

def tick (x w : Overhead) : Overhead := 4*x+2+5*(48*w^2+264*w+24)

def fuse (x w d : Overhead) : Overhead :=
  2*tick x (w+1) + 3*reversal (12*(w+1)^2+67*(w+1)+6) w d

def block (x w v B : Overhead) : Overhead :=
  2*(B*1*tick x w + w*(4*1+2+30*1*v)) + (2*(w*1*fuse x w v) + 1*(4*x+2+5*v))

def setup (B t l w c : Overhead) : Overhead :=
  B*block t w (13+17*w) B + 1*(13+17*w)*(4*l+2+5) +
    3*1*(4*row+2+5*(3*c))

def meterTime (C b x t w c : Overhead) : Overhead :=
  2*(b*(C*tick x w)) + (2*(w*1*fuse t w (2*c)) + 2*(1*(125*c^2+86*c+4)))

def branch (B U : Overhead) (g C : ℕ) :=
  meterTime (const C) (peaks B) test (scan B) words (fields g) +
    (2*setup B (scan B) (header B) words (fields g) + U)

def gates (B U : Overhead) (g C : ℕ) :=
  3*(nodes*(peaks B*branch B U g C))+26*(keys*digitsBound)+101*nodes+161

theorem fuse_mono {x y d e : ℕ} (hx : x ≤ y) (hd : d ≤ e) (w : ℕ) :
    Routing.fuseCost x w d ≤ Routing.fuseCost y w e := by
  unfold Routing.fuseCost Routing.tickCost Routing.reversalCost
  gcongr

theorem loader_mono {t t' l l' w c c' : ℕ} (ht : t ≤ t') (hl : l ≤ l') (hc : c ≤ c')
    (B : ℕ) : Loader.cost 1 B t l w c ≤ Loader.cost 1 B t' l' w c' := by
  unfold Loader.cost Block.blockCost
  have := fuse_mono ht (le_refl (13+17*w)) w
  unfold Routing.tickCost
  gcongr

theorem meter_mono {t t' x x' w c c' b b' : ℕ} (ht : t ≤ t') (hx : x ≤ x') (hc : c ≤ c')
    (hb : b ≤ b') (C : ℕ) : meterCost 2 1 C b x t w c ≤ meterCost 2 1 C b' x' t' w c' := by
  unfold meterCost callOverhead Routing.tickCost
  have := fuse_mono ht (Nat.mul_le_mul_left 2 hc) w
  gcongr

variable {B U : Overhead} {Q q m : ℕ}

theorem branch_le (hn : 1 ≤ n) (hs : S ≤ n) (hh : h ≤ n) (hN : N ≤ C*n)
    (hQ : 4 ≤ Q) (hB : 64 ≤ B Q) (hq : q ≤ Q) (hm : m ≤ 2^Q) (g : ℕ) (ha : a ≤ n*U Q) :
    loanLength (binary Q) Q q (B Q) (words Q) m g S a n h N ≤ n*branch B U g C Q := by
  let c := Fintype.card (RecordWires m g)
  let M := outerColors (B Q) Q
  let t := filterCost (binary Q) Q (q+1) (innerCount Q) (words Q) M
  let l := commandCost (innerCount Q) (words Q) M
  have ht : t ≤ scan B Q := scan_le hQ hB hq
  have hl : l ≤ header B Q := header_le hQ hB
  have hc : c ≤ fields g Q := fields_le hm g
  have h₁ := (meter_scale hh hN M (testCost (binary Q) Q (q+1)) t (words Q) c).trans
    (Nat.mul_le_mul_left _ (meter_mono ht (test_le hq) hc (peaks_le hQ hB) C))
  have h₂ := (loader_scale hn hs (B Q) t l (words Q) c).trans
    (Nat.mul_le_mul_left _ (loader_mono ht hl hc (B Q)))
  refine (Nat.add_le_add h₁ (Nat.add_le_add (Nat.mul_le_mul_left 2 h₂) ha)).trans_eq ?_
  change _ = n*(meterCost 2 1 C (peaks B Q) (test Q) (scan B Q) (words Q) (fields g Q) +
    (2*Loader.cost 1 (B Q) (scan B Q) (header B Q) (words Q) (fields g Q)+U Q))
  ring

theorem gates_le (hn : 1 ≤ n) (hs : S ≤ n) (hh : h ≤ n) (hN : N ≤ C*n)
    (hQ : 4 ≤ Q) (hB : 64 ≤ B Q) (hq : q ≤ Q) (hm : m ≤ 2^Q) (g : ℕ) (ha : a ≤ n*U Q) :
    price (binary Q) Q (B Q) q (words Q) m g S a n h N ≤ n*gates B U g C Q := by
  have hb := branch_le hn hs hh hN hQ hB hq hm g ha
  have hk := (innerCount_bounds hQ).2
  have hM := peaks_le hQ hB
  have hL : 2*Q*(q+1)*(binary Q).digits ≤ keys Q*digitsBound Q :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hq)) (digits_le Q)
  unfold price runLength
  calc
    _ ≤ 3*(2*Q*(peaks B Q*(n*branch B U g C Q))) +
        26*(n*(keys Q*digitsBound Q)) + 101*(n*(2*Q)) + n*161 := by
      have h₁ := hL.trans (Nat.le_mul_of_pos_left _ hn)
      have h₂ := hk.trans (Nat.le_mul_of_pos_left _ hn)
      have h₃ : 161 ≤ n*161 := Nat.le_mul_of_pos_left _ hn
      gcongr
    _ = _ := by
      change _ = n*(3*(2*Q*(peaks B Q*branch B U g C Q)) +
        26*(keys Q*digitsBound Q)+101*(2*Q)+161)
      ring

end CoulombDynamics.Workspace.Borrow.Bounds
