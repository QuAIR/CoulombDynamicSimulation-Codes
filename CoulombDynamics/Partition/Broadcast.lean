module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.RowOps

/-!
# Forward and backward distribution of coherent row values
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Parallel

open Workspace Workspace.Routing Execution Segment

variable {A : Type} [Fintype A] [Address A] [DecidableEq A] {n k : ℕ} [NeZero n]

def interior (A : Type) [Fintype A] [Address A] [DecidableEq A] :=
  permute (Function.Embedding.prodMap (Function.Embedding.refl (Fin n))
    (Function.Embedding.inr (α := Unit) (β := A)))

def forward (A : Type) [Fintype A] [Address A] [DecidableEq A] (hn : n ≤ 2^k) :=
  (segmented (Segment.copy A) copy_assoc hn).thenNet (interior (n := n) A)

def backward (A : Type) [Fintype A] [Address A] [DecidableEq A] (hn : n ≤ 2^k) :=
  ((reverseRows n (Marked A)).thenNet (forward A hn)).thenNet (reverseRows n A)

def broadcastCost (k a : ℕ) :=
  scanCost k (a + a^2 + 35*a + 33) (1+a) + (a+1) + (1+a)

theorem forward_rate (A : Type) [Fintype A] [Address A] [DecidableEq A] (hn : n ≤ 2^k) :
    Rate (forward A hn) n (broadcastCost k (Fintype.card A)) := by
  have hs := segmented_rate (Segment.copy A) copy_assoc hn
  rw [show (Segment.copy A).size = Fintype.card A from Network.size_route _] at hs
  unfold broadcastCost
  refine hs.compose (permute_rate _ ?_ (by omega)) ?_
  · simp [Fintype.card_prod,Nat.mul_add]
  · simp [Block,Marked,Fintype.card_prod]

theorem backward_rate (A : Type) [Fintype A] [Address A] [DecidableEq A] (hn : n ≤ 2^k) :
    Rate (backward A hn) n
      ((1 + Fintype.card A + 1) + broadcastCost k (Fintype.card A) + (1 + Fintype.card A) +
        (Fintype.card A + 1) + Fintype.card A) := by
  have hr := reverse_rate n (Marked A)
  simp only [Marked,Fintype.card_sum,Fintype.card_unit] at hr
  refine (hr.compose (forward_rate A hn) ?_).compose (reverse_rate n A) ?_
  · simp [Block,Fintype.card_prod]
  · simp [Fintype.card_prod]

theorem forward_at (hn : n ≤ 2^k) (x : Bits (Block n (Marked A))) {i j : Fin n}
    (h : i ≤ j) (hi : i.val = 0 ∨ mark (get x i) = 1)
    (hs : ∀ q, i < q → q ≤ j → mark (get x q) ≠ 1) :
    get ((forward A hn).run x) j = field (get x i) := by
  change field (inclusive (joint (operation (Segment.copy A))) (get x) j) = _
  have he : i.val + (j.val-i.val) = j.val := by omega
  let j' : Fin n := ⟨i.val + (j.val-i.val),by omega⟩
  have hj : j' = j := Fin.ext he
  rw [← hj]
  refine distribute (a := i.val) (t := j.val - i.val) (get x) j'.isLt hi ?_
  intro u hu ht
  exact hs ⟨i.val+u+1,ht⟩ (show i.val < i.val + u + 1 by omega)
    (show i.val + u + 1 ≤ j.val by omega)

theorem backward_at (hn : n ≤ 2^k) (x : Bits (Block n (Marked A))) {i j : Fin n}
    (h : i ≤ j) (hj : j.val+1 = n ∨ mark (get x j) = 1)
    (hs : ∀ q, i ≤ q → q < j → mark (get x q) ≠ 1) :
    get ((backward A hn).run x) i = field (get x j) := by
  let r := (reverseRows n (Marked A)).run x
  have hu : j.rev.val = 0 ∨ mark (get r j.rev) = 1 := by
    simp only [r,get_reverse,Fin.rev_rev,Fin.val_rev]
    rcases hj with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  have hv (q : Fin n) (ha : j.rev < q) (hb : q ≤ i.rev) : mark (get r q) ≠ 1 := by
    dsimp only [r]
    rw [get_reverse]
    exact hs _ (by simp only [Fin.le_def,Fin.val_rev] at *; omega)
      (by simp only [Fin.lt_def,Fin.val_rev] at *; omega)
  have ha := forward_at hn r (show j.rev ≤ i.rev by simpa using h) hu hv
  rw [show get r j.rev = get x j by simp [r,get_reverse]] at ha
  exact ha

end CoulombDynamics.Partition.Parallel
