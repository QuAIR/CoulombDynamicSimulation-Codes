module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Joint

/-!
# Parallel prefix levels with reversible storage

One level copies the input array, uses disjoint pairs of old words, and
exchanges the resulting array with the input. All earlier arrays are
retained until the final reverse pass.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

set_option synthInstance.maxSize 2048

open Execution Borrow Function.Embedding

variable {A : Type} [Fintype A] [Address A] [DecidableEq A] (p : Network (A ⊕ A) A)
  {n : ℕ} [NeZero n]

def copyAt (n : ℕ) : (Block n A ⊕ Block n A) ↪ Level p n :=
  sumMap (Function.Embedding.refl _) inl

def nextAt (n : ℕ) : (Block n A ⊕ Block n A) ↪ Level p n :=
  sumMap (Function.Embedding.refl _) (inl.trans inr)

def level (n r : ℕ) [NeZero n] : Code (Level p n) :=
  Code.onWires (copyAt p n) (copyRows _) ++ combine p n r ++
    Code.onWires (nextAt p n) (swapRows _)

theorem level_moves (r : ℕ) (x : Fin n → Bits A) :
    Moves (level p n r) (Sum.elim (Function.uncurry x) 0)
      (levelState p (advance (joint p) r x) x x) := by
  have hc : Moves (Code.onWires (copyAt p n) (copyRows _)) (Sum.elim (Function.uncurry x) 0)
      (levelState p x x 0) := by
    apply Moves.onWires
    · convert copyRows_zero (Function.uncurry x) using 1 <;> funext i <;> cases i <;> rfl
    rw [rest_eq_iff]
    rintro (i|i|i|i) h
    · rfl
    · exact False.elim (h ⟨.inr i,rfl⟩)
    · rfl
    rfl
  refine (hc.append (combine_moves p r x)).append ?_
  apply Moves.onWires
  · convert swapRows_moves (Function.uncurry x)
      (Function.uncurry (advance (joint p) r x)) using 1 <;> funext i <;> cases i <;> rfl
  rw [rest_eq_iff]
  rintro (i|i|i|i) h
  · exact False.elim (h ⟨.inl i,rfl⟩)
  · rfl
  · exact False.elim (h ⟨.inr i,rfl⟩)
  rfl

theorem level_length (n r : ℕ) [NeZero n] :
    (level p n r).length ≤ n * (2*p.cost + 5 * Fintype.card A) := by
  rw [level,List.length_append,List.length_append,Code.length_onWires,Code.length_onWires,
    copyRows_length]
  refine (Nat.add_le_add (Nat.add_le_add le_rfl (combine_length p _ _))
    (swapRows_length _)).trans_eq ?_
  simp only [Block,Fintype.card_prod,Fintype.card_fin]
  ring

theorem level_depth (n r : ℕ) [NeZero n] :
    RunsIn (Code.compile (level p n r)) (2*p.cost + Fintype.card A + 4) := by
  rw [level,Code.compile_append,Code.compile_append,Code.compile_onWires,Code.compile_onWires]
  exact ((((copyRows_depth _).map _).serial (combine_depth p _ _)).serial
    ((swapRows_depth _).map _)).weaken (by omega)

abbrev ScanData (n d : ℕ) := History (Block n A) (LevelBank p n) d

def levels (n : ℕ) [NeZero n] : (l : List ℕ) → Code (ScanData p n l.length)
  | [] => []
  | r :: l => Code.onWires start (level p n r) ++ Code.onWires later (levels n l)

theorem levels_moves (l : List ℕ) (x : Fin n → Bits A) :
    ∃ v, Moves (levels p n l) (Sum.elim (Function.uncurry x) 0)
      (Sum.elim (Function.uncurry (scanList (joint p) l x)) v) := by
  induction l generalizing x with
  | nil => exact ⟨0,.nil _⟩
  | cons r l ih =>
    obtain ⟨v,hv⟩ := ih (advance (joint p) r x)
    exact ⟨_,history_moves (level_moves p r x) hv⟩

theorem levels_length (n : ℕ) [NeZero n] (l : List ℕ) :
    (levels p n l).length ≤ l.length * (n * (2*p.cost + 5*Fintype.card A)) := by
  induction l with
  | nil => simp [levels]
  | cons r l ih =>
    rw [levels,List.length_append,Code.length_onWires,Code.length_onWires,List.length_cons,
      Nat.succ_mul,Nat.add_comm _ (n * _)]
    exact Nat.add_le_add (level_length p _ _) ih

theorem levels_depth (n : ℕ) [NeZero n] (l : List ℕ) :
    RunsIn (Code.compile (levels p n l)) (l.length * (2*p.cost + Fintype.card A + 4)) := by
  induction l with
  | nil => simp [levels]; exact .empty
  | cons r l ih =>
    let c := 2*p.cost + Fintype.card A + 4
    rw [levels,Code.compile_append,Code.compile_onWires,Code.compile_onWires,
      show (r::l).length * c = c + l.length * c by rw [List.length_cons,Nat.succ_mul,Nat.add_comm]]
    exact ((level_depth p _ _).map _).serial (ih.map _)

end CoulombDynamics.Workspace.Routing
