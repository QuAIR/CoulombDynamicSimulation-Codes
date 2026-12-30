module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Scatter

/-!
# Physical resource bounds for the partial scatter
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Exchange

open Workspace Workspace.Routing Execution
set_option synthInstance.maxSize 2048

def sortCost (k w d : ℕ) := (k+1)^2 * switchCost (wide k w) d

def stageCost (k w d : ℕ) := 4 * wide k w + 3 * (d+1) + (sortCost k w d + sortCost k w d)

def cost (k w d : ℕ) := stageCost k w d + 3 * (d+1) + stageCost k w d

def bankSpace (k w d : ℕ) := wide k w + d +
  (k+1)^2 * (13 * wide k w ^ 2 + 72 * wide k w + 9)

def space (k w d : ℕ) := w + 1 + d + (bankSpace k w d + bankSpace k w d)

variable {k w : ℕ} {I : Type}

theorem half_rows (k f g : ℕ) : f * (2^k * g) ≤ 2^(k+1) * (f * g) := by
  rw [Nat.mul_left_comm f]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem bank_wires (k w : ℕ) (I : Type) [Fintype I] [Address I] :
    Fintype.card (Bank k w I) ≤ 2^(k+1) * bankSpace k w (Fintype.card I) := by
  refine (sort_wires k (wide k w) I).trans ?_
  rw [bankSpace]
  conv_rhs => rw [Nat.mul_add]
  exact Nat.add_le_add_left (half_rows _ _ _) _

theorem wires (k w : ℕ) (I : Type) [Fintype I] [Address I] :
    Fintype.card (Wires k w I) ≤ 2^(k+1) * space k w (Fintype.card I) := by
  change Fintype.card (Data k (w+1) I ⊕ Bank k w I ⊕ Bank k w I) ≤ _
  rw [Fintype.card_sum, Fintype.card_sum, space]
  conv_rhs => rw [Nat.mul_add, Nat.mul_add _ (bankSpace _ _ _)]
  refine Nat.add_le_add ?_ (Nat.add_le_add (bank_wires ..) (bank_wires ..))
  simp [Routing.Data, Cell, Index]

theorem swap_length_bound (k : ℕ) (I : Type) [Fintype I] [Address I] :
    (swapRows (Payload k I)).length ≤ 2^(k+1) * (3 * (Fintype.card I + 1)) := by
  refine (swapRows_length _).trans ?_
  simp only [Payload, Fintype.card_prod, Index, Fintype.card_fin]
  rw [Nat.mul_left_comm 3]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem stage_length (k w : ℕ) (I : Type) [Fintype I] [Address I] (right : Bool) :
    (stage k w I right).length ≤ 2^(k+1) * stageCost k w (Fintype.card I) := by
  have h := (sort_length k (wide k w) I).trans (half_rows _ _ _)
  simp only [stage, both, Code.length_onWires, List.length_append]
  rw [stageCost, Nat.mul_add, Nat.mul_add, Nat.mul_add _ (sortCost _ _ _)]
  exact Nat.add_le_add (Nat.add_le_add (key_length ..) (swap_length_bound ..)) (Nat.add_le_add h h)

theorem length (k w : ℕ) (I : Type) [Fintype I] [Address I] :
    (apply k w I).length ≤ 2^(k+1) * cost k w (Fintype.card I) := by
  simp only [apply, List.length_append, Code.length_onWires, Code.length_inverse]
  rw [cost, Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (stage_length ..) (swap_length_bound ..)) (stage_length ..)

theorem swap_depth (k : ℕ) (I : Type) [Fintype I] [Address I] [DecidableEq I] :
    RunsIn (Code.compile (swapRows (Payload k I))) (3 * (Fintype.card I + 1)) :=
  (swapRows_depth _).weaken (by omega)

theorem stage_depth (k w : ℕ) (I : Type) [Fintype I] [Address I] [DecidableEq I] (right : Bool) :
    RunsIn (Code.compile (stage k w I right)) (stageCost k w (Fintype.card I)) := by
  have h := sort_depth k (wide k w) I
  simp only [stage, both, Code.compile_append, Code.compile_onWires]
  exact ((key_depth ..).serial ((swap_depth ..).map _)).serial ((h.map _).serial (h.map _))

theorem depth (k w : ℕ) (I : Type) [Fintype I] [Address I] [DecidableEq I] :
    RunsIn (Code.compile (apply k w I)) (cost k w (Fintype.card I)) := by
  simp only [apply, Code.compile_append, Code.compile_onWires]
  exact ((stage_depth ..).serial ((swap_depth ..).map _)).serial (reverse_depth (stage_depth ..))

end CoulombDynamics.Partition.Exchange
