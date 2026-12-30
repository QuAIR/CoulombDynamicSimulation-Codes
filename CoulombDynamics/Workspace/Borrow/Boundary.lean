module

public import CoulombDynamics.Workspace.Borrow.Top

/-!
# Uniform polynomial bounds for the scalar control circuits

All prices here are functions of the chosen precision scale. The number
of dynamic records appears later as a single linear factor. The binary
field depends only on the precision, including at the outermost node.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Bounds

open Execution Overhead CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open scoped Classical
set_option maxHeartbeats 1400000

def binary (Q : ℕ) := Seed.chosen (2^(4*Q+1))

def digitsBound : Overhead := 2*(4*input+1)+1
def nodes : Overhead := 2*input
def words : Overhead := 2*input+2
def keys : Overhead := 2*input*(input+1)
def peaks (B : Overhead) : Overhead := 256*B*input^2
def fields (g : ℕ) : Overhead := 3*(input+2)+const g

variable {Q q N m g B : ℕ}

theorem digits_le (Q : ℕ) : (binary Q).digits ≤ digitsBound Q :=
  Seed.chosen_digits (le_refl _)

theorem binary_size (hN : 2*N ≤ 2^Q) (hc : outerColors B Q ≤ N) :
    Seed.requirement (4*N) (outerColors B Q) Q ≤ 2^(binary Q).digits := by
  apply le_trans _ (Seed.chosen_large _)
  have hz : 4*N ≤ 2^(Q+1) := by rw [pow_succ]; omega
  have hv : outerColors B Q ≤ 2^Q := by omega
  rw [Seed.requirement,show 4*Q+1 = (Q+1+Q) + 2*Q by omega,pow_add,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hz hv)

theorem fields_le (hm : m ≤ 2^Q) (g : ℕ) :
    Fintype.card (RecordWires m g) ≤ fields g Q := by
  rw [card_recordWires]
  change _ ≤ 3*(Q+2)+g
  refine Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.clog_le_of_le_pow ?_))
    (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
  rw [pow_add]
  have : 0 < 2^Q := by positivity
  omega

def point (d k : Overhead) : Overhead :=
  2*(d+k*d) + (d+k*(6*d+d*(6+d+1)+d*(1+d*(1+d*(17+4)+4)+d+1)) +
    (104*d^3+324*d^2+53*d)+d) + 3*d + (26*d^2+148*d+21)

def test : Overhead := point digitsBound keys

def tag : Overhead := 26*(nodes+1)^2 + 152*(nodes+1) + 47
def tallies (B : Overhead) : Overhead := 1+peaks B*(13*words^2+76*words+7+7)
def scan (B : Overhead) : Overhead := tag+tallies B+7+test+7
def header (B : Overhead) : Overhead := tag+tallies B+7+1+7
def row : Overhead := 26*words^2+152*words+40

theorem test_le (hq : q ≤ Q) : testCost (binary Q) Q (q+1) ≤ test Q := by
  change pointCost (binary Q).digits (2*Q*(q+1)) ≤ pointCost (digitsBound Q) (2*Q*(Q+1))
  unfold pointCost Seed.BinaryField.networkCost Seed.BinaryField.siteCost
  have := digits_le Q
  gcongr

variable {B : Overhead}

theorem peaks_le (hQ : 4 ≤ Q) (hB : 64 ≤ B Q) : outerColors (B Q) Q ≤ peaks B Q :=
  (outerColors_bounds hQ hB).2

theorem scan_le (hQ : 4 ≤ Q) (hB : 64 ≤ B Q) (hq : q ≤ Q) :
    filterCost (binary Q) Q (q+1) (innerCount Q) (words Q) (outerColors (B Q) Q) ≤ scan B Q := by
  change tagCost (innerCount Q) + fitsCost (words Q) (outerColors (B Q) Q) + 7 +
      testCost (binary Q) Q (q+1) + 7 ≤
    tagCost (2*Q) + fitsCost (words Q) (peaks B Q) + 7 + test Q + 7
  have := (innerCount_bounds hQ).2
  have := peaks_le hQ hB
  have := test_le hq
  unfold tagCost fitsCost
  gcongr

theorem header_le (hQ : 4 ≤ Q) (hB : 64 ≤ B Q) :
    commandCost (innerCount Q) (words Q) (outerColors (B Q) Q) ≤ header B Q := by
  change commandCost _ _ _ ≤ commandCost (2*Q) (words Q) (peaks B Q)
  have := (innerCount_bounds hQ).2
  have := peaks_le hQ hB
  unfold commandCost tagCost fitsCost
  gcongr

def endControl (d w : Overhead) : Overhead := 4*d + 40*(w+1)^2 + 240*(w+1)+40
def mid (w : Overhead) : Overhead := endControl (12*(w+1)^2 + 67*(w+1)+6) w

def memory (t w : Overhead) : Overhead :=
  2*((w+1)+(24*(w+1)^2+133*(w+1)+12)+(t+2))+mid w+2

def loader (t l w : Overhead) : Overhead :=
  memory t w+(t+2)+(w+((24*w^2+133*w+12+(t+2))+3)) + ((l+2)+(26*w^2+152*w+40+2))

def scratch (B : Overhead) : Overhead := loader (scan B) (header B) words

theorem scratch_le (hQ : 4 ≤ Q) (hB : 64 ≤ B Q) (hq : q ≤ Q) :
    Loader.scratch (filterCost (binary Q) Q (q+1) (innerCount Q) (words Q) (outerColors (B Q) Q))
      (commandCost (innerCount Q) (words Q) (outerColors (B Q) Q)) (words Q) ≤ scratch B Q := by
  change _ ≤ Loader.scratch (scan B Q) (header B Q) (words Q)
  have := scan_le hQ hB hq
  have := header_le hQ hB
  unfold Loader.scratch Block.streamMemory Routing.partitionMemory
  gcongr

def meter (b m t w a : Overhead) : Overhead :=
  b*w+((24*w^2+133*w+12+(m+2))+(memory t w+(a+1)))

def space (B : Overhead) (g : ℕ) : Overhead :=
  meter (peaks B) test (scan B) words (fields g) + 2*(keys*digitsBound+nodes)+7

theorem space_le (hQ : 4 ≤ Q) (hB : 64 ≤ B Q) (hq : q ≤ Q) (hm : m ≤ 2^Q) (g : ℕ) :
    totalWidth (binary Q) Q (B Q) q (words Q) m g ≤ space B g Q := by
  change _ ≤ meterBudget (peaks B Q) (test Q) (scan B Q) (words Q) (fields g Q) +
    2*(2*Q*(Q+1)*digitsBound Q+2*Q)+7
  have := scan_le hQ hB hq
  have := test_le hq
  have := digits_le Q
  have := peaks_le hQ hB
  have := fields_le hm g
  have := (innerCount_bounds hQ).2
  unfold totalWidth wireBudget meterBudget Routing.partitionMemory
  gcongr

end CoulombDynamics.Workspace.Borrow.Bounds
