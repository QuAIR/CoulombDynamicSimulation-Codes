module

public import CoulombDynamics.Partition.IssueCost
public import CoulombDynamics.Partition.PaceArrays

/-!
# A uniform streamed schedule for the complete classical dispatcher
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

def pass (a : Overhead) := a+2
def link (a b c : Overhead) := a+b+c+1
def pair (a b c d : Overhead) := (a+b+1)+(c+d+1)*3+(c+d)+1

def prefixCost (a b : Overhead) :=
  let k := input
  let x := 2*(k*(2*a+5*b+4))+b+k*(3*b+a)+1
  let z := (b+1)*3 + (2*a+b+2) + 1 + (b+1)*5 + 1
  x + (2*(k*z+1)+(b+1)*3+2) + 6

def grouped (a b : Overhead) := prefixCost (a+b^2+35*b+33) (1+b)
def forwardFee (b : Overhead) := link (grouped b b) ((b+1)*3) (1+b)
def backwardFee (b : Overhead) := link (link ((1+b+1)*3) (forwardFee b) (1+b)) ((b+1)*3) b

def distributedFee : Overhead :=
  let a := link (pass beaconFee) (forwardFee volumeKey) (1+volumeKey)
  pair (pass header) a header volumeKey

def addFee : Overhead := 12*input^2+61*input+6
def tallyFee : Overhead := link (pass chargeFee) (prefixCost addFee input) input
def totalFee : Overhead := link (pass (1+input)) (backwardFee input) (1+input)
def ledgerFee : Overhead := pair tallyFee (link tallyFee totalFee input) input input

def runningFee : Overhead := link (grouped addFee input) ((input+1)*3) (1+input)

def columnFee : Overhead :=
  let c := colors*(1+input)
  let d := colors*input
  link (link ((c+1)*3) (colors*runningFee+runningFee+1) c) ((d+1)*3) d

def rankFee : Overhead := link (pass ballotFee) columnFee (colors*(1+input))
def tailFee : Overhead := pair (pass (fromHeader lastFee)) rankFee 1 rowsBits
def censusFee : Overhead := link tailFee (backwardFee rowsBits) (1+rowsBits)
def ticketFee : Overhead :=
  let x := pair rankFee censusFee rowsBits rowsBits
  let y := pair ledgerFee x ledgerBits (rowsBits+rowsBits)
  pair ((start+1)*3) y start (ledgerBits+(rowsBits+rowsBits))

def planFee : Overhead := link (link distributedFee ticketFee start) (pass issueFee) ticketBits

theorem unit_card (H : ℕ) : Fintype.card Unit ≤ (1 : Overhead) H := Fintype.card_unit.le

theorem addition (hw : w ≤ H) : (Network.add w).size ≤ addFee H := by
  refine (Network.size_add w).trans ?_
  change _ ≤ 12*H^2+61*H+6
  gcongr

namespace Room

variable [NeZero S]

def distribution (a : Room N Q P w H) (hn : S ≤ 2^k) (hk : k ≤ H) :
    Pace S (distributedFee H) (distributed N Q P w hn) :=
  (Pace.rows S _ a.headSize).zip
    ((Pace.rows S _ a.beaconSize).series (Pace.forward _ hn hk a.keyBits)
      (cardPlus (unit_card H) a.keyBits))
    a.heads a.keyBits

def booking (a : Room N Q P w H) (hn : S ≤ 2^k) (hk : k ≤ H) :
    Pace S (ledgerFee H) (ledger N Q P w hn) := by
  have hw := cardWord a.storage
  have hm := cardPlus (unit_card H) hw
  let x : Pace S (tallyFee H) (tally N Q P w hn) :=
    (Pace.rows S _ a.chargeSize).series
      (Pace.scan (Network.add w) Segment.add_assoc hn hk (addition a.storage) hw) hw
  let t : Pace S (totalFee H) (total w hn) :=
    (Pace.rows S _ (markless_cost a.storage)).series (Pace.backward _ hn hk hw) hm
  exact x.zip (x.series t hw) hw hw

def ranking (a : Room N Q P w H) (hn : S ≤ 2^k) (hk : k ≤ H) :
    Pace S (rankFee H) (ranks N Q P w hn) := by
  have hw := cardWord a.storage
  have hm := cardPlus (unit_card H) hw
  let x : Pace S (runningFee H) (running w hn) :=
    (Pace.segmented (Network.add w) Segment.add_assoc hn hk (addition a.storage) hw).series
      (Pace.interior S _ hw) hm
  have hc : Fintype.card (Hue Q × Segment.Marked (Fin w)) ≤ (colors*(1+input)) H := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul a.spectrum hm
  exact (Pace.rows S _ a.ballotSize).series (x.columns a.spectrum hm hw) hc

def populations (a : Room N Q P w H) (hn : S ≤ 2^k) (hk : k ≤ H) :
    Pace S (censusFee H) (census N Q P w hn) :=
  ((Pace.rows S _ (a.headSize.chain (last_cost a.storage) a.heads)).zip
    (a.ranking hn hk) (unit_card H) a.counts).series
    (Pace.backward _ hn hk a.counts) (cardPlus (unit_card H) a.counts)

def stage (a : Room N Q P w H) (hn : S ≤ 2^k) (hk : k ≤ H) :
    Pace S (ticketFee H) (ticket N Q P w hn) := by
  let x := (a.ranking hn hk).zip (a.populations hn hk) a.counts a.counts
  let y := (a.booking hn hk).zip x a.sums (cardPlus a.counts a.counts)
  exact (Pace.keep S _ a.starts).zip y a.starts (cardPlus a.sums (cardPlus a.counts a.counts))

def schedule (a : Room N Q P w H) (R : ℕ) (hn : S ≤ 2^k) (hk : k ≤ H) :
    Pace S (planFee H) (plan N Q P w R hn) :=
  ((a.distribution hn hk).series (a.stage hn hk) a.starts).series
    (Pace.rows S _ (a.issueSize R)) a.tickets

end Room

end CoulombDynamics.Partition.Window.Dispatch.Costs
