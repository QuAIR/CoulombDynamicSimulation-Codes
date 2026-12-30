module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Reversal

/-!
# Exchanging the middle runs by three reversals

The left run has length u and contains a selected records. The right run
starts with b selected records. We exchange [a,u) and [u,u+b), preserving
the order inside each interval, including both empty-run cases.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow

variable {n u a b w : ℕ}

def middle (a u b : ℕ) : Equiv.Perm (Fin n) :=
  ((mirror_twice a (u+b)).toPerm _).trans (((mirror_twice u (u+b)).toPerm _).trans
    ((mirror_twice a u).toPerm _))

theorem middle_val (ha : a ≤ u) (hb : u+b ≤ n) (i : Fin n) :
    (middle a u b i).val =
      if i.val < a then i.val else if i.val < a+b then u+i.val-a
      else if i.val < u+b then i.val-b else i.val := by
  change (mirror a u (mirror u (u+b) (mirror a (u+b) i))).val = _
  rw [mirror_val,mirror_val,mirror_val]
  split_ifs <;> omega

def rawActive (a u b : ℕ) (i : Fin n) : Prop :=
  if i.val < u then i.val < a else i.val < u+b

theorem middle_active (ha : a ≤ u) (hb : u+b ≤ n) (i : Fin n) :
    rawActive a u b (middle a u b i) ↔ i.val < a+b := by
  rw [rawActive,middle_val ha hb]
  split_ifs <;> omega

theorem middle_lt (ha : a ≤ u) (hb : u+b ≤ n) {i j : Fin n} (h : i < j)
    (he : i.val < a+b ↔ j.val < a+b) : middle a u b i < middle a u b j := by
  rw [Fin.lt_def,middle_val ha hb,middle_val ha hb]
  split_ifs <;> omega

abbrev Counts (w : ℕ) := Fin (w+1) ⊕ Fin (w+1)

def endpointsBudget (w : ℕ) := 12*(w+1)^2 + 67*(w+1)+6

abbrev midBudget (w : ℕ) := endBudget (endpointsBudget w) w

def beginAt (w : ℕ) : Network (Counts w) (Fin (w+1)) := Network.route Sum.inl

def divideAt (w u : ℕ) : Network (Counts w) (Fin (w+1)) :=
  Network.constant _ (digits (w+1) u)

def finishAt (w u : ℕ) : Network (Counts w) (Fin (w+1)) :=
  (Network.route Sum.inr).thenNet (Network.offset (w+1) u)

theorem beginAt_le (w : ℕ) : (beginAt w).size ≤ endpointsBudget w := by
  simp [beginAt,endpointsBudget]; omega

theorem divideAt_le (w u : ℕ) : (divideAt w u).size ≤ endpointsBudget w := by
  simp [divideAt,endpointsBudget]; omega

theorem finishAt_le (w u : ℕ) : (finishAt w u).size ≤ endpointsBudget w := by
  simp [finishAt,endpointsBudget]
  have := Network.size_offset (w+1) u
  omega

def leftRun (w u : ℕ) : Endpoints (Counts w) (endpointsBudget w) w :=
  ⟨beginAt w,divideAt w u,beginAt_le w,divideAt_le w u⟩

def rightRun (w u : ℕ) : Endpoints (Counts w) (endpointsBudget w) w :=
  ⟨divideAt w u,finishAt w u,divideAt_le w u,finishAt_le w u⟩

def bothRuns (w u : ℕ) : Endpoints (Counts w) (endpointsBudget w) w :=
  ⟨beginAt w,finishAt w u,beginAt_le w,finishAt_le w u⟩

def counts (w a b : ℕ) : Bits (Counts w) := Sum.elim (digits (w+1) a) (digits (w+1) b)

variable [NeZero n] {I : Type} [Fintype I] [Address I]

def cross (n : ℕ) [NeZero n] (w u : ℕ) (I : Type) [Fintype I] [Address I] :
    Code (ControlledWires (Fin n × I) (Counts w) (midBudget w)) :=
  (leftRun w u).reversal n I ++ (rightRun w u).reversal n I ++ (bothRuns w u).reversal n I

theorem cross_length (n : ℕ) [NeZero n] (w u : ℕ) (I : Type) [Fintype I] [Address I] :
    (cross n w u I).length ≤ n*(3*reversalCost (endpointsBudget w) w (Fintype.card I)) := by
  rw [cross,List.length_append,List.length_append]
  exact (Nat.add_le_add (Nat.add_le_add (Endpoints.reversal_length ..)
    (Endpoints.reversal_length ..)) (Endpoints.reversal_length ..)).trans_eq (by ring)

theorem cross_moves [DecidableEq I] (ha : a ≤ u) (hb : u+b ≤ n) (hn : n < 2^w)
    (x : Fin n → Bits I) : Moves (cross n w u I) (triple (Function.uncurry x) (counts w a b) 0)
      (triple (Function.uncurry (x ∘ middle a u b)) (counts w a b) 0) := by
  have hn' : n < 2^(w+1) := by rw [pow_succ]; omega
  let z := counts w a b
  have h₁ : value ((beginAt w).run z) = a := by
    change value (digits (w+1) a) = _
    rw [value_digits,Nat.mod_eq_of_lt (by omega)]
  have h₂ : value ((divideAt w u).run z) = u := by
    change value (digits (w+1) u) = _
    rw [value_digits,Nat.mod_eq_of_lt (by omega)]
  have h₃ : value ((finishAt w u).run z) = u+b := by
    rw [finishAt,Network.run_thenNet,Network.value_offset]
    change (value (digits (w+1) b) + u) % _ = _
    rw [value_digits,Nat.mod_eq_of_lt (show b < 2^(w+1) by omega),
      Nat.mod_eq_of_lt (by omega),Nat.add_comm]
  have hm (e : Endpoints (Counts w) (endpointsBudget w) w) {i j : ℕ}
      (hi : value (e.left.run z) = i) (hj : value (e.right.run z) = j)
      (hij : i ≤ j) (hj' : j ≤ n) (y : Fin n → Bits I) :
      Moves (e.reversal n I) (triple (Function.uncurry y) z 0)
        (triple (Function.uncurry (y ∘ mirror i j)) z 0) := by
    subst i j
    exact e.reversal_moves z hij hj' hn y
  exact (((hm (leftRun w u) h₁ h₂ ha (by omega) x).append
    (hm (rightRun w u) h₂ h₃ (by omega) hb _))).append
      (hm (bothRuns w u) h₁ h₃ (by omega) hb _)

end CoulombDynamics.Workspace.Routing
