module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.History

/-!
# Reversible parallel sort, route and scatter

The saved wires contain only comparisons of keys. Inverse scatter allows
an arbitrary new payload at each destination. The sortable array has
2^(k+1) rows. A one-row array needs no switches or saved wires.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

set_option synthInstance.maxSize 2048

open Execution Borrow

variable {k w : ℕ} {I : Type}

abbrev SortWires (k w : ℕ) (I : Type) := Wires k w I (sort k true).length

def packet (w : ℕ) (x : Rows k ℕ) (y : Rows k (Bits I)) : Rows k (Bits (Cell w I)) :=
  fun i => Sum.elim (digits w (x i)) (y i)

def input (w : ℕ) (x : Rows (k+1) ℕ) (y : Rows (k+1) (Bits I)) : Bits (SortWires k w I) :=
  Sum.elim (Function.uncurry (packet w x y)) 0

def output (w : ℕ) (x : Rows (k+1) ℕ) (z : Rows (k+1) (Bits I)) : Bits (SortWires k w I) :=
  Sum.elim (Function.uncurry (packet w (x ∘ (rank x).symm) z)) (trace w (sort k true) x)

theorem keys_packet (x : Rows k ℕ) (hx : ∀ i, x i < 2^w) (y : Rows k (Bits I)) :
    keys (packet w x y) = x := by
  funext i
  change value (digits w (x i)) = _
  rw [value_digits,Nat.mod_eq_of_lt (hx i)]

theorem stable_width (x : Rows k ℕ) (hx : ∀ i, x i < 2^w) (i : Index k) :
    stableKey x i < 2^(w+k) := by
  have hm := Nat.mul_le_mul_right (2^k) (hx i)
  rw [Nat.succ_mul] at hm
  rw [stableKey,pow_add]
  omega

def sortCircuit (k w : ℕ) (I : Type) [Fintype I] [Address I] := run w I (sort k true)

variable [Fintype I] [Address I] [DecidableEq I]

theorem sort_moves (x : Rows (k+1) ℕ) (hx : ∀ i, x i < 2^w) (y : Rows (k+1) (Bits I)) :
    Moves (sortCircuit k w I) (input w x y) (output w x (y ∘ (rank x).symm)) := by
  have h := run_moves (sort k true) (packet w x y)
  rw [keys_packet x hx] at h
  exact h

theorem scatter_moves (x : Rows (k+1) ℕ) (hx : ∀ i, x i < 2^w) (z : Rows (k+1) (Bits I)) :
    Moves (Code.inverse (sortCircuit k w I)) (output w x z) (input w x (z ∘ rank x)) := by
  have he : (z ∘ rank x) ∘ (rank x).symm = z := by funext; simp
  have h := (sort_moves x hx (z ∘ rank x)).inverse
  rw [he] at h
  exact h

theorem route_moves (a : Equiv.Perm (Index (k+1))) (hw : k+1 ≤ w) (y : Rows (k+1) (Bits I)) :
    let x := fun i => (a i).val
    Moves (sortCircuit k w I) (input w x y) (output w x (y ∘ a.symm)) := by
  have h := sort_moves (fun i => (a i).val) (w:=w)
    (fun i => lt_of_lt_of_le (a i).isLt (Nat.pow_le_pow_right (by decide) hw)) y
  rw [rank_address] at h
  exact h

theorem unroute_moves (a : Equiv.Perm (Index (k+1))) (hw : k+1 ≤ w) (z : Rows (k+1) (Bits I)) :
    let x := fun i => (a i).val
    Moves (Code.inverse (sortCircuit k w I)) (output w x z) (input w x (z ∘ a)) := by
  have h := scatter_moves (fun i => (a i).val) (w:=w)
    (fun i => lt_of_lt_of_le (a i).isLt (Nat.pow_le_pow_right (by decide) hw)) z
  rw [rank_address] at h
  exact h

theorem sort_stable (x : Rows (k+1) ℕ) (hx : ∀ i, x i < 2^w) (y : Rows (k+1) (Bits I)) :
    let r := rank (stableKey x)
    Moves (sortCircuit k (w+(k+1)) I) (input (w+(k+1)) (stableKey x) y)
      (output (w+(k+1)) (stableKey x) (y ∘ r.symm)) ∧
    (∀ i j, r i < r j ↔ x i < x j ∨ x i = x j ∧ i < j) :=
  ⟨sort_moves _ (stable_width x hx) _,fun _ _ => stable_rank _⟩

theorem layer_bound (k : ℕ) : (sort k true).length ≤ (k+1)^2 := by
  nlinarith [sort_layers k true]

omit [DecidableEq I] in
theorem sort_length (k w : ℕ) (I : Type) [Fintype I] [Address I] :
    (sortCircuit k w I).length ≤ (k+1)^2 * (2^k * switchCost w (Fintype.card I)) :=
  (run_length (sort k true)).trans (Nat.mul_le_mul_right _ (layer_bound k))

theorem sort_depth (k w : ℕ) (I : Type) [Fintype I] [Address I] [DecidableEq I] :
    RunsIn (Code.compile (sortCircuit k w I)) ((k+1)^2 * switchCost w (Fintype.card I)) :=
  (run_depth (sort k true)).weaken (Nat.mul_le_mul_right _ (layer_bound k))

theorem scatter_depth (k w : ℕ) (I : Type) [Fintype I] [Address I] [DecidableEq I] :
    RunsIn (Code.compile (Code.inverse (sortCircuit k w I))) ((k+1)^2 * switchCost w (Fintype.card I)) :=
  reverse_depth (sort_depth _ _ _)

omit [DecidableEq I] in
theorem sort_wires (k w : ℕ) (I : Type) [Fintype I] [Address I] :
    Fintype.card (SortWires k w I) ≤ 2^(k+1) * (w+Fintype.card I) +
      (k+1)^2 * (2^k * (13*w^2 + 72*w + 9)) := by
  simp only [SortWires,Wires,History,Data,Bank,Index,Cell,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_fin]
  have hh := aux_card w
  simp only [Fintype.card_sum] at hh
  exact Nat.add_le_add_left (Nat.mul_le_mul (layer_bound k)
    (Nat.mul_le_mul_left _ hh)) _

end CoulombDynamics.Workspace.Routing
