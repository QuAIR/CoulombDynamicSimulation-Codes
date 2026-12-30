module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.DispatchWidths

/-!
# Composition rules for polynomial-size local networks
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

def choice (c a b u : Overhead) := c+a+b+u^2+28*u+1
def wordOp (a b : Overhead) := a+b+RatesPoly.word input

def collected (j o a : Overhead) := (j*o)*(a+1+o+j*o+1)+j*o+j*o

def Size {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]
    (H : ℕ) (p : Network I O) (a : Overhead) := p.size ≤ a H

namespace Size

variable {I O U : Type} [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]
  [Fintype U] [Address U] [DecidableEq U] {a b c d : Overhead} {p : Network I O} {s t : Network I Unit}

theorem join {q : Network I U} (hp : Size H p a) (hq : Size H q b) :
    Size H (p.fork q) (a+b) := by
  rw [Size,size_fork]
  exact Nat.add_le_add hp hq

theorem chain {q : Network O U} (hp : Size H p a) (hq : Size H q b) (hc : Fintype.card O ≤ c H) :
    Size H (p.thenNet q) (a+b+c) := by
  rw [Size,size_thenNet]
  exact Nat.add_le_add (Nat.add_le_add hp hq) hc

theorem both (hs : Size H s a) (ht : Size H t b) : Size H (s.times t) (a+b+7) := by
  rw [Size,size_times]
  exact Nat.add_le_add_right (Nat.add_le_add hs ht) _

theorem flip (hs : Size H s a) : Size H s.negate (a+5) := by
  rw [Size,size_negate]
  exact Nat.add_le_add_right hs _

theorem choose {q : Network I O} (hs : Size H s c) (hp : Size H p a) (hq : Size H q b)
    (ho : Fintype.card O ≤ d H) : Size H (mux s p q) (choice c a b d) := by
  refine (size_mux _ _ _).trans ?_
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hs hp) hq) (Nat.pow_le_pow_left ho _))
    (Nat.mul_le_mul_left _ ho)) _

theorem take (f : O → I) (ho : Fintype.card O ≤ d H) : Size H (Network.route f) d := by
  rw [Size,size_route]
  exact ho

theorem blank (x : Bits O) (ho : Fintype.card O ≤ d H) : Size H (constant I x) d := by
  rw [Size,size_constant]
  exact ho

theorem array (f : U → Network I O) (hj : Fintype.card U ≤ a H)
    (ho : Fintype.card O ≤ b H) (hf : ∀ i, Size H (f i) c) :
    Size H (Partition.Row.collect f) (collected a b c) := by
  refine (Partition.Row.size_collect f (b := c H) hf).trans ?_
  change _ ≤ Partition.Row.collectCost (a H) (b H) (c H)
  unfold Partition.Row.collectCost
  gcongr

theorem lit (hw : w ≤ H) (r : ℕ) : Size H (Natural.literal I w r) input := by
  rw [Size,size_literal]
  exact hw

variable {l r : WordNet I w}

theorem plus (hw : w ≤ H) (h₁ : Size H l a) (h₂ : Size H r b) :
    Size H (Natural.sum l r) (wordOp a b) :=
  (size_sum _ _).trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) (fee_mono hw))

theorem mul (hw : w ≤ H) (h₁ : Size H l a) (h₂ : Size H r b) :
    Size H (Natural.product l r) (wordOp a b) :=
  (size_product _ _).trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) (fee_mono hw))

theorem sub (hw : w ≤ H) (h₁ : Size H l a) (h₂ : Size H r b) :
    Size H (Natural.minus l r) (wordOp a b) :=
  (size_minus _ _).trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) (fee_mono hw))

theorem div (hw : w ≤ H) (h₁ : Size H l a) (h₂ : Size H r b) :
    Size H (Natural.quotient l r) (wordOp a b) :=
  (size_quotient _ _).trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) (fee_mono hw))

theorem mod (hw : w ≤ H) (h₁ : Size H l a) (h₂ : Size H r b) :
    Size H (Natural.remainder l r) (wordOp a b) :=
  (size_remainder _ _).trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) (fee_mono hw))

theorem eq (hw : w ≤ H) (h₁ : Size H l a) (h₂ : Size H r b) :
    Size H (Natural.eqv l r) (wordOp a b) :=
  (size_eqv _ _).trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) (fee_mono hw))

theorem le (hw : w ≤ H) (h₁ : Size H l a) (h₂ : Size H r b) :
    Size H (Natural.leq l r) (wordOp a b) :=
  (size_leq _ _).trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) (fee_mono hw))

theorem lt (hw : w ≤ H) (h₁ : Size H l a) (h₂ : Size H r b) :
    Size H (Natural.less l r) (wordOp a b) :=
  (size_less _ _).trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) (fee_mono hw))

end Size

theorem cardWord (hw : w ≤ H) : Fintype.card (Fin w) ≤ input H :=
  (Fintype.card_fin _).le.trans hw

theorem cardPlus {I O : Type} [Fintype I] [Fintype O] [Address O] {a b : Overhead}
    (hi : Fintype.card I ≤ a H) (ho : Fintype.card O ≤ b H) :
    Fintype.card (I ⊕ O) ≤ (a+b) H := by
  rw [Fintype.card_sum]
  exact Nat.add_le_add hi ho

end CoulombDynamics.Partition.Window.Dispatch.Costs
