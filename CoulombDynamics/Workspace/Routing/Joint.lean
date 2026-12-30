module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Inclusive
public import CoulombDynamics.Workspace.Routing.CopyRows
public import CoulombDynamics.Workspace.Routing.History

/-!
# A prefix cell for a supplied associative Boolean circuit
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow Function.Embedding

variable {A : Type} [Fintype A] [Address A] [DecidableEq A] (p : Network (A ⊕ A) A)

def joint (x y : Bits A) := p.run (Sum.elim x y)

abbrev LocalAux := A ⊕ p.Mem

abbrev JointWires := (A ⊕ A) ⊕ A ⊕ LocalAux p

def fallback : (A ⊕ A) ↪ JointWires p := sumMap inr inl

def jointCode (useBoth : Prop) [Decidable useBoth] : Code (JointWires p) :=
  if useBoth then p.xorOut else Code.onWires (fallback p) (copyRows A)

theorem joint_length (useBoth : Prop) [Decidable useBoth] :
    (jointCode p useBoth).length ≤ 2 * p.cost + Fintype.card A := by
  unfold jointCode
  split <;> simp [copyRows_length]

theorem joint_moves (x y : Bits A) (useBoth : Prop) [Decidable useBoth] :
    Moves (jointCode p useBoth) (triple (Sum.elim x y) 0 0)
      (triple (Sum.elim x y) (if useBoth then joint p x y else y) 0) := by
  unfold jointCode
  split
  · exact p.cleanOut_moves _
  apply Moves.onWires
  · convert copyRows_zero y using 1 <;> funext i <;> cases i <;> rfl
  rw [rest_eq_iff]
  rintro ((i|i)|i|a) hi
  · rfl
  · rfl
  · exact False.elim (hi ⟨.inr i,rfl⟩)
  rfl

open Fin.NatCast

variable {n : ℕ} [NeZero n]

def previous (n r : ℕ) [NeZero n] : Equiv.Perm (Fin n) := Equiv.subRight (r : Fin n)

theorem previous_eq (i : Fin n) {r : ℕ} (h : r ≤ i.val) : previous n r i = prev i r := by
  have hr : (r : Fin n).val = r := Nat.mod_eq_of_lt (h.trans_lt i.isLt)
  change i - (r : Fin n) = _
  apply Fin.ext
  rw [Fin.sub_val_of_le (show (r : Fin n) ≤ i from hr.le.trans h),hr]
  rfl

abbrev Block (n : ℕ) (A : Type) := Fin n × A

abbrev LevelBank (n : ℕ) := Block n A ⊕ Block n A ⊕ Fin n × LocalAux p

abbrev Level (n : ℕ) := Block n A ⊕ LevelBank p n

def combineAt (r : ℕ) (i : Fin n) : JointWires p ↪ Level p n where
  toFun
    | .inl (.inl a) => .inr (.inl (previous n r i,a))
    | .inl (.inr a) => .inl (i,a)
    | .inr (.inl a) => .inr (.inr (.inl (i,a)))
    | .inr (.inr a) => .inr (.inr (.inr (i,a)))
  inj' := by rintro ((a|a)|a|a) ((b|b)|b|b) h <;> simp_all

omit [Address A] in
theorem combineAt_apart (r : ℕ) (i j : Fin n) (h : i ≠ j) :
    Apart (combineAt p r i) (combineAt p r j) := by
  rintro ((a|a)|a|a) ((b|b)|b|b) <;> simp [combineAt,h]

def combine (n r : ℕ) [NeZero n] : Code (Level p n) :=
  across (combineAt p r) (fun i => jointCode p (r ≤ i.val))

theorem combine_length (n r : ℕ) [NeZero n] :
    (combine p n r).length ≤ n * (2*p.cost + Fintype.card A) := by
  simpa only [combine,Fintype.card_fin] using
    across_length (combineAt p (n:=n) r) (fun i => jointCode p (r ≤ i.val))
      (fun _ => joint_length p _)

theorem combine_depth (n r : ℕ) [NeZero n] :
    RunsIn (Code.compile (combine p n r)) (2*p.cost + Fintype.card A) :=
  across_depth _ _ (combineAt_apart p _) (fun _ => joint_length p _)

def levelState (x y z : Fin n → Bits A) : Bits (Level p n) :=
  Sum.elim (Function.uncurry x) (triple (Function.uncurry y) (Function.uncurry z) 0)

theorem combine_moves (r : ℕ) (x : Fin n → Bits A) :
    Moves (combine p n r) (levelState p x x 0)
      (levelState p x x (advance (joint p) r x)) := by
  apply across_moves _ _ (combineAt_apart p _)
  · intro i
    convert joint_moves p (x (previous n r i)) (x i) (r ≤ i.val) using 1
    · funext j
      rcases j with (a|a)|a|a <;> rfl
    funext j
    rcases j with (a|a)|a|a
    · rfl
    · rfl
    · change advance (joint p) r x i a =
        (if r ≤ i.val then joint p (x (previous n r i)) (x i) else x i) a
      by_cases h : r ≤ i.val
      · rw [advance,ite_eq_left h,ite_eq_left h,previous_eq i h]
      rw [advance,ite_eq_right h,ite_eq_right h]
    rfl
  rintro (i|i|⟨i,a⟩|i) h
  · rfl
  · rfl
  · exact False.elim (h i ⟨.inr (.inl a),rfl⟩)
  rfl

end CoulombDynamics.Workspace.Routing
