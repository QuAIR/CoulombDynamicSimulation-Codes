module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Advance

/-!
# Circuit for the compressed product

The recursion follows matrix multiplication order. The final call is
not followed by an increment. A list of any length is permitted, while
the physical leaf uses exactly p+1 positions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution

namespace Layout

set_option synthInstance.maxSize 1024

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
  {p b : ℕ} (Q : Code (Query.Cell D A b)) (c : ℕ)

abbrev wordList (l : List (Fin (p+1))) (u : Query.Coin p b c) :=
  l.map fun i => Query.selectedWord Q i u

def counted : (l : List (Fin (p+1))) → Exact (encodeReg D (Fin b ⊕ A) p b c)
    (lift (fun u => Counter.counted 0 (Grid.capacity p) (wordList Q c l u)))
  | [] => (Exact.one _).cast (by simp only [wordList, List.map_nil, Counter.counted, lift_one])
  | i :: l =>
    ((advance D (Fin b ⊕ A) p b c).mul ((step Q i c).mul (counted l))).cast
      (by rw [lift_mul, lift_mul]; rfl)

def compressed : (l : List (Fin (p+1))) → Exact (encodeReg D (Fin b ⊕ A) p b c)
    (lift (fun u => Counter.compressed 0 (Grid.capacity p) (wordList Q c l u)))
  | [] => (Exact.one _).cast (by simp only [wordList, List.map_nil, Counter.compressed, lift_one])
  | i :: l => ((step Q i c).mul (counted Q c l)).cast (by rw [lift_mul]; rfl)

def positionGates (s p b gates : ℕ) := advanceGates s p + Query.stepBound p b gates
def positionWidth (s p b : ℕ) := advanceWidth s p + (1 + b + Workspace.Sampling.stepCost p b)

theorem gates_counted (l : List (Fin (p+1))) :
    (counted Q c l).gates ≤ l.length * positionGates (Fintype.card (Fin b ⊕ A)) p b Q.length := by
  induction l with
  | nil =>
    rw [counted, Exact.gates_cast]
    simp [Exact.gates, Exact.one]
  | cons i l ih =>
    have ha := gates_advance D (Fin b ⊕ A) p b c
    have hs := gates_step Q i c
    rw [counted, Exact.gates_cast, Exact.gates_mul, Exact.gates_mul, List.length_cons, Nat.succ_mul]
    unfold positionGates at *
    omega

theorem gates_compressed (l : List (Fin (p+1))) :
    (compressed Q c l).gates ≤ l.length * positionGates (Fintype.card (Fin b ⊕ A)) p b Q.length := by
  cases l with
  | nil =>
    rw [compressed, Exact.gates_cast]
    simp [Exact.gates, Exact.one]
  | cons i l =>
    have ih := gates_counted Q c l
    have hs := gates_step Q i c
    rw [compressed, Exact.gates_cast, Exact.gates_mul, List.length_cons, Nat.succ_mul]
    unfold positionGates at *
    omega

theorem width_counted (l : List (Fin (p+1))) :
    (counted Q c l).width ≤ l.length * positionWidth (Fintype.card (Fin b ⊕ A)) p b := by
  induction l with
  | nil =>
    rw [counted, Exact.width_cast]
    simp [Exact.width, Exact.one]
    exact Fintype.card_eq_zero
  | cons i l ih =>
    have ha := width_advance D (Fin b ⊕ A) p b c
    have hs := width_step Q i c
    rw [counted, Exact.width_cast, Exact.width_mul, Exact.width_mul, List.length_cons, Nat.succ_mul]
    unfold positionWidth at *
    omega

theorem width_compressed (l : List (Fin (p+1))) :
    (compressed Q c l).width ≤ l.length * positionWidth (Fintype.card (Fin b ⊕ A)) p b := by
  cases l with
  | nil =>
    rw [compressed, Exact.width_cast]
    simp [Exact.width, Exact.one]
    exact Fintype.card_eq_zero
  | cons i l =>
    have ih := width_counted Q c l
    have hs := width_step Q i c
    rw [compressed, Exact.width_cast, Exact.width_mul, List.length_cons, Nat.succ_mul]
    unfold positionWidth at *
    omega

def allCalls (p : ℕ) :
    Exact (encodeReg D (Fin b ⊕ A) p b c)
      (lift fun u => Counter.compressed 0 (Grid.capacity p)
        (Grid.words (Query.call Q) (Grid.coinEquiv p b c u))) := by
  refine (compressed Q c (List.ofFn (id : Fin (p+1) → Fin (p+1)))).cast ?_
  congr 1
  funext u
  rw [wordList, List.map_ofFn]
  exact congrArg (Counter.compressed _ _) (Query.words_eq Q u)

theorem gates_allCalls (p : ℕ) :
    (allCalls Q c p).gates ≤ (p+1) * positionGates (Fintype.card (Fin b ⊕ A)) p b Q.length := by
  rw [allCalls, Exact.gates_cast]
  simpa only [List.length_ofFn] using gates_compressed Q c (List.ofFn (id : Fin (p+1) → Fin (p+1)))

theorem width_allCalls (p : ℕ) :
    (allCalls Q c p).width ≤ (p+1) * positionWidth (Fintype.card (Fin b ⊕ A)) p b := by
  rw [allCalls, Exact.width_cast]
  simpa only [List.length_ofFn] using width_compressed Q c (List.ofFn (id : Fin (p+1) → Fin (p+1)))

end Layout
end CoulombDynamics.Leaf
