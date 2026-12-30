module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Pace
public import CoulombDynamics.Partition.Broadcast

/-!
# Streamed column loops, broadcasts and associative scans
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Pace

open Workspace Workspace.Routing Execution CoulombDynamics.Uniform
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {I O A B : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype A] [Address A] [DecidableEq A] [Fintype B] [Address B] [DecidableEq B] {n m k a b c d u : ℕ}

def series {p : Network I (Block n A)} {q : Network (Block n A) O}
    (x : Pace n a p) (y : Pace n b q) (hc : Fintype.card A ≤ c) :
    Pace n (a+b+c+1) (p.thenNet q) :=
  x.follow y (by rw [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_le_mul_left _ hc)

def keep (n : ℕ) (A : Type) [Fintype A] [Address A] [DecidableEq A] (h : Fintype.card A ≤ a) :
    Pace n ((a+1)*3) (Parallel.keep n A) :=
  permute _ (by rw [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_le_mul_left _ h)

def reverse (n : ℕ) (A : Type) [Fintype A] [Address A] [DecidableEq A] (h : Fintype.card A ≤ a) :
    Pace n ((a+1)*3) (Parallel.reverseRows n A) :=
  permute _ (by rw [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_le_mul_left _ h)

def zip {p : Network I (Block n A)} {q : Network I (Block n B)}
    (x : Pace n a p) (y : Pace n b q) (hc : Fintype.card A ≤ c) (hd : Fintype.card B ≤ d) :
    Pace n ((a+b+1)+(c+d+1)*3+(c+d)+1) (Parallel.zip p q) := by
  have he : Fintype.card (Block n (A ⊕ B)) ≤ n*(c+d) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add hc hd)
  exact (x.pair y).follow (permute (Equiv.prodSumDistrib _ _ _).toEmbedding he)
    (by rw [← Fintype.card_congr (Equiv.prodSumDistrib _ _ _)]; exact he)

def columns {p : Network (Block n A) (Block n B)}
    (x : Pace n a p) (hm : m ≤ u) (hc : Fintype.card A ≤ c) (hd : Fintype.card B ≤ d) :
    Pace n (((u*c+1)*3 + (u*a+a+1) + u*c + 1) + (u*d+1)*3 + u*d + 1)
      (Parallel.columns m p) := by
  have he : Fintype.card (Fin m × Block n A) ≤ n*(u*c) := by
    simp only [Block,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.mul_left_comm m n]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hc)
  have hf : Fintype.card (Block n (Fin m × B)) ≤ n*(u*d) := by
    simp only [Block,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hd)
  have hg : Fintype.card (Fin m × Block n B) ≤ n*(u*d) := by
    simp only [Block,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.mul_left_comm m n]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hd)
  exact ((permute Parallel.transposePort he).follow
    ((x.duplicate m).lift (Nat.succ_le_succ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _))) he).follow
      (permute Parallel.transposePort hf) hg

def prefixCost (k a b : ℕ) :=
  Parallel.scanCost k a b + prefixRate a b k + 6

variable [NeZero n]

def scan (p : Network (A ⊕ A) A) (ha : Parallel.Associative p) (hn : n ≤ 2^k) (hk : k ≤ u)
    (hp : p.size ≤ a) (hb : Fintype.card A ≤ b) :
    Pace n (prefixCost u a b) (Parallel.scan p ha hn) where
  rate := (Parallel.scan_rate p ha hn).lift (by
    apply le_add_right
    apply le_add_right
    unfold Parallel.scanCost
    gcongr)
  walk := (prefixWalk p n k).mono le_rfl (by
    apply le_add_right
    apply le_add_left
    have ht := p.cost_le.trans hp
    unfold prefixRate levelRate
    gcongr) (Nat.le_add_left ..)
  tags := prefix_annotated p n k

def segmented (p : Network (A ⊕ A) A) (ha : Parallel.Associative p) (hn : n ≤ 2^k) (hk : k ≤ u)
    (hp : p.size ≤ a) (hb : Fintype.card A ≤ b) :
    Pace n (prefixCost u (a+b^2+35*b+33) (1+b)) (Parallel.segmented p ha hn) :=
  scan _ (Segment.operation_assoc p ha) hn hk ((Segment.size_operation p).trans (by gcongr))
    (by rw [Fintype.card_sum,Fintype.card_unit]; exact Nat.add_le_add_left hb _)

def interior (n : ℕ) (A : Type) [Fintype A] [Address A] [DecidableEq A] (h : Fintype.card A ≤ a) :
    Pace n ((a+1)*3) (Parallel.interior (n := n) A) :=
  permute _ (by rw [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_le_mul_left _ h)

def forwardCost (u b : ℕ) :=
  prefixCost u (b+b^2+35*b+33) (1+b) + (b+1)*3 + (1+b) + 1

def backwardCost (u b : ℕ) :=
  ((1+b+1)*3+forwardCost u b+(1+b)+1)+(b+1)*3+b+1

def forward (A : Type) [Fintype A] [Address A] [DecidableEq A] (hn : n ≤ 2^k)
    (hk : k ≤ u) (hb : Fintype.card A ≤ b) :
    Pace n (forwardCost u b) (Parallel.forward A hn) :=
  (segmented (Segment.copy A) Segment.copy_assoc hn hk
    ((Network.size_route _).le.trans hb) hb).series (interior n A hb)
    (c := 1+b) (by rw [Fintype.card_sum,Fintype.card_unit]; exact Nat.add_le_add_left hb _)

def backward (A : Type) [Fintype A] [Address A] [DecidableEq A] (hn : n ≤ 2^k)
    (hk : k ≤ u) (hb : Fintype.card A ≤ b) :
    Pace n (backwardCost u b) (Parallel.backward A hn) := by
  have hi : Fintype.card (Segment.Marked A) ≤ 1+b := by
    rw [Fintype.card_sum,Fintype.card_unit]
    exact Nat.add_le_add_left hb _
  exact ((reverse n _ hi).series (forward A hn hk hb) hi).series (reverse n _ hb) hb

end CoulombDynamics.Partition.Pace
