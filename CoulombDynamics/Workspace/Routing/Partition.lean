module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Subarray

/-!
# Stable in-place partition of an arbitrary array

At each internal node two scans recover the loads from the same seed.
The circuit processes the two halves consecutively, so one bank of
scratch wires suffices for the entire tree. It stores no array of keys.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

set_option synthInstance.maxSize 2048

open Execution Borrow

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [Address I] {n m w k : ℕ}

theorem halfBound (n : ℕ) : n/2 ≤ n := by omega

def partitionTree (w : ℕ) (I : Type) [Fintype I] [Address I] :
    (k n : ℕ) → (Fin n → Guard X m) → Code (ArrayWires n I X m w)
  | 0, _, _ => []
  | k+1, n, s =>
    if h : 1 < n then
      letI : NeZero n := ⟨by omega⟩
      let hu := halfBound n
      let l := s ∘ firstAt hu
      let r := s ∘ lastAt hu
      Code.onWires (subarray (leftAddr hu)) (partitionTree w I k _ l) ++
        Code.onWires (subarray (rightAddr hu)) (partitionTree w I k _ r) ++
        fuse (n:=n) l r w I
    else []

theorem partitionTree_length (w : ℕ) (I : Type) [Fintype I] [Address I] (k : ℕ) (s : Fin n → Guard X m) :
    (partitionTree w I k n s).length ≤ k*n*fuseCost m w (Fintype.card I) := by
  induction k generalizing n with
  | zero => simp [partitionTree]
  | succ k ih =>
    by_cases h : 1 < n
    · let _ : NeZero n := ⟨by omega⟩
      let hu := halfBound n
      rw [partitionTree,dite_eq_left h,List.length_append,List.length_append,
        Code.length_onWires,Code.length_onWires]
      refine (Nat.add_le_add (Nat.add_le_add (ih (s ∘ firstAt hu)) (ih (s ∘ lastAt hu)))
        (fuse_length _ _ hu _ _)).trans_eq ?_
      rw [← add_mul,← mul_add,Nat.add_sub_of_le hu,Nat.succ_mul,add_mul]
    rw [partitionTree,dite_eq_right h]
    exact Nat.zero_le _

variable [DecidableEq I]

theorem partitionTree_moves (w : ℕ) (I : Type) [Fintype I] [Address I] [DecidableEq I]
    (k : ℕ) (s : Fin n → Guard X m) (hn : n < 2^w) (hk : n ≤ 2^k) (z : Bits X) :
    ∃ p, Stable s z p ∧ ∀ x,
      Moves (partitionTree w I k n s) (arrayState m w z x) (arrayState m w z (x ∘ p)) := by
  induction k generalizing n with
  | zero =>
    refine ⟨Equiv.refl _,stable_small _ _ (by simpa using hk),?_⟩
    exact fun _ => Moves.nil _
  | succ k ih =>
    rw [pow_succ] at hk
    by_cases h : 1 < n
    · let _ : NeZero n := ⟨by omega⟩
      let hu := halfBound n
      let l := s ∘ firstAt hu
      let r := s ∘ lastAt hu
      obtain ⟨p,hp,hc⟩ := ih l (by omega) (by omega)
      obtain ⟨q,hq,hd⟩ := ih r (by omega) (by omega)
      refine ⟨_,stable_middle (s:=s) (hu:=hu) hp hq,?_⟩
      intro x
      rw [partitionTree,dite_eq_left h]
      exact (halves_moves hu hc hd x).append (fuse_moves l r hu hn z _)
    refine ⟨Equiv.refl _,stable_small _ _ (by omega),?_⟩
    intro x
    rw [partitionTree,dite_eq_right h]
    exact Moves.nil _

/-- The word width also bounds the recursion depth. -/
def partition (w : ℕ) (I : Type) [Fintype I] [Address I] (s : Fin n → Guard X m) :=
  partitionTree w I w n s

omit [DecidableEq I] in
theorem partition_length (w : ℕ) (I : Type) [Fintype I] [Address I] (s : Fin n → Guard X m) :
    (partition w I s).length ≤ w*n*fuseCost m w (Fintype.card I) :=
  partitionTree_length ..

/-- Input and output payloads may be unrelated. The same inverse
addresses are used by the whole direct sum over new payloads. -/
theorem partition_moves (w : ℕ) (I : Type) [Fintype I] [Address I] [DecidableEq I]
    (s : Fin n → Guard X m) (hn : n < 2^w) (z : Bits X) :
    ∃ p, Stable s z p ∧
      (∀ x, Moves (partition w I s) (arrayState m w z x) (arrayState m w z (x ∘ p))) ∧
      ∀ y, Moves (Code.inverse (partition w I s)) (arrayState m w z y)
        (arrayState m w z (y ∘ p.symm)) := by
  obtain ⟨p,hp,hm⟩ := partitionTree_moves w I w s hn hn.le z
  refine ⟨p,hp,hm,fun y => ?_⟩
  have he : (y ∘ p.symm) ∘ p = y := by funext; simp
  have hh := (hm (y ∘ p.symm)).inverse
  rw [he] at hh
  exact hh

omit [DecidableEq I] in
theorem partition_wires (n m w : ℕ) (I X : Type) [Fintype I] [Address I] [Fintype X] :
    Fintype.card (ArrayWires n I X m w) ≤
      n*Fintype.card I + (Fintype.card X + partitionMemory m w) := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
  exact Nat.add_le_add_left (Nat.add_le_add_left (scratch_size m w) _) _

end CoulombDynamics.Workspace.Routing
