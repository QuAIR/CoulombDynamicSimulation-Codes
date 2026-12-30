module

public import CoulombDynamics.Partition.LocalCosts

/-!
# Local costs of markers, coherent color keys and prefix charges
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch.Costs

open Workspace Workspace.Network Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

open Execution.Overhead

variable {H : ℕ}

def firstFee : Overhead := wordOp input input
def lastFee : Overhead := wordOp (wordOp input input) input
def bigFee : Overhead := 1+wordOp input input+7
def fromHeader (p : Overhead) := header+p+header
def fromKey (p : Overhead) := volumeKey+p+volumeKey
def beaconFee : Overhead := fromHeader firstFee + volumeKey
def awakeFee : Overhead := fromHeader bigFee + fromKey 19 + 7
def chargeFee : Overhead :=
  choice (awakeFee + fromHeader firstFee + 7) (fromHeader input) input input
def dyeFee : Overhead :=
  (volumeKey + fromHeader input) + tintFee + (volumeKey + input)
def voteFee : Overhead :=
  fromHeader firstFee + choice (fromHeader 1 + wordOp dyeFee input + 7) input input input
def ballotFee : Overhead := collected colors (1+input) voteFee

theorem first_cost (hw : w ≤ H) : Size H (Read.first w) firstFee :=
  Size.eq hw (show Size H (Read.offset w) input by rw [Size,Read.word_size]; exact hw) (Size.lit hw _)

theorem last_cost (hw : w ≤ H) : Size H (Read.last w) lastFee :=
  Size.eq hw (Size.plus hw
    (show Size H (Read.offset w) input by rw [Size,Read.word_size]; exact hw) (Size.lit hw _))
    (show Size H (Read.slots w) input by rw [Size,Read.word_size]; exact hw)

theorem big_cost (hw : w ≤ H) (Q : ℕ) : Size H (Read.big w Q) bigFee :=
  Size.both (a := 1) (s := Read.valid w) (by rw [Size,Read.valid_size]; exact le_rfl)
    (Size.le hw (Size.lit hw (leafWidth Q))
      (show Size H (Read.slots w) input by rw [Size,Read.word_size]; exact hw))

theorem markless_cost (hw : w ≤ H) : Size H (markless w) (1+input) := by
  rw [Size,markless,size_fork,size_fixed,size_route,Fintype.card_fin]
  exact Nat.add_le_add_left hw _

namespace Room

variable (a : Room N Q P w H)
include a

theorem headSize : Size H (headerPort N Q P w) header := by
  rw [Size,headerPort,size_left]
  exact a.heads

theorem keySize : Size H (keyPort N Q P w) volumeKey := by
  rw [Size,keyPort,size_right]
  exact a.keyBits

theorem beaconSize : Size H (beacon N Q P w) beaconFee :=
  (a.headSize.chain (first_cost a.storage) a.heads).join a.keySize

theorem awakeSize : Size H (awake N Q P w) awakeFee :=
  (a.headSize.chain (big_cost a.storage Q) a.heads).both (a.keySize.chain
    (show Size H (ControlWord.active (SeedWires N Q P) (innerCount Q)) 19 by
      rw [Size,active_size]; exact le_rfl) a.keyBits)

theorem headerWord (i : Fin 5) :
    Size H ((headerPort N Q P w).thenNet (Read.word w i)) (fromHeader input) :=
  a.headSize.chain (show Size H (Read.word w i) input by rw [Size,Read.word_size]; exact a.storage)
    a.heads

theorem chargeSize : Size H (charge N Q P w) chargeFee :=
  (a.awakeSize.both (a.headSize.chain (first_cost a.storage) a.heads)).choose
    (a.headerWord 1) (Size.lit a.storage 0) (cardWord a.storage)

theorem dyeSize : Size H (dye N Q P w) dyeFee :=
  (a.keySize.join (a.headerWord 4)).chain
    (show Size H (tint N Q P w) tintFee from a.tint_bound)
    (cardPlus a.keyBits (cardWord a.storage))

theorem voteSize (t : Hue Q) : Size H (vote N Q P w t) voteFee :=
  (a.headSize.chain (first_cost a.storage) a.heads).join
    (((a.headSize.chain (show Size H (Read.used w) 1 by rw [Size,Read.used_size]; exact le_rfl)
      a.heads).both (Size.eq a.storage a.dyeSize (Size.lit a.storage t.val))).choose
        (Size.lit a.storage 1) (Size.lit a.storage 0) (cardWord a.storage))

theorem ballotSize : Size H (ballots N Q P w) ballotFee := by
  have hc : Fintype.card (Hue Q) ≤ colors H := (Fintype.card_fin _).le.trans a.spectrum
  have ho : Fintype.card Unit ≤ (1 : Overhead) H := Fintype.card_unit.le
  exact Size.array _ hc (cardPlus ho (cardWord a.storage)) a.voteSize

end Room

end CoulombDynamics.Partition.Window.Dispatch.Costs
