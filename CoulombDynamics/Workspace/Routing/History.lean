module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Deck

/-!
# Retaining comparison bits through serial composition

The comparison history depends only on the input keys. Scratch space in
each bank is returned to zero. The reverse circuit consumes this history.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

set_option synthInstance.maxSize 2048

open Execution Borrow Function.Embedding

variable {D A : Type} {d : ℕ}

abbrev History (D A : Type) (d : ℕ) := D ⊕ Fin d × A

def start : (D ⊕ A) ↪ History D A (d+1) :=
  sumMap (Function.Embedding.refl _) ⟨fun a => (0,a),by intro i j h; exact congrArg Prod.snd h⟩

def later : History D A d ↪ History D A (d+1) :=
  sumMap (Function.Embedding.refl _) ⟨fun p => (p.1.succ,p.2),by
    rintro ⟨i,a⟩ ⟨j,b⟩ h; simp_all⟩

def record (y : Bits A) (z : Bits (Fin d × A)) : Bits (Fin (d+1) × A) :=
  fun p => Fin.cases (y p.2) (fun i => z (i,p.2)) p.1

variable [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]

theorem history_moves {p : Code (D ⊕ A)} {q : Code (History D A d)}
    {x y z : Bits D} {u : Bits A} {v : Bits (Fin d × A)}
    (h : Moves p (Sum.elim x 0) (Sum.elim y u))
    (g : Moves q (Sum.elim y 0) (Sum.elim z v)) :
    Moves (Code.onWires start p ++ Code.onWires later q) (Sum.elim x 0)
      (Sum.elim z (record u v)) := by
  let mid : Bits (History D A (d+1)) := Sum.elim y (record u 0)
  have hm : Moves (Code.onWires start p) (Sum.elim x 0) mid := by
    apply Moves.onWires
    · convert h using 1 <;> funext a <;> cases a <;> rfl
    rw [rest_eq_iff]
    rintro (i|⟨i,a⟩) hi
    · exact False.elim (hi ⟨.inl i,rfl⟩)
    cases i using Fin.cases with
    | zero => exact False.elim (hi ⟨.inr a,rfl⟩)
    | succ => rfl
  refine hm.append ?_
  apply Moves.onWires
  · convert g using 1 <;> funext a <;> cases a <;> rfl
  rw [rest_eq_iff]
  rintro (i|⟨i,a⟩) hi
  · exact False.elim (hi ⟨.inl i,rfl⟩)
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact False.elim (hi ⟨.inr (i,a),rfl⟩)

variable {k w : ℕ} {I : Type}

abbrev Wires (k w : ℕ) (I : Type) (d : ℕ) := History (Data k w I) (Bank k w) d

instance instDecidableEqWires [DecidableEq I] : DecidableEq (Wires k w I d) :=
  inferInstanceAs (DecidableEq (Data k w I ⊕ Fin d × Bank k w))

def trace (w : ℕ) : (l : List (Layer k)) → Rows (k+1) ℕ → Bits (Fin l.length × Bank k w)
  | [],_ => 0
  | e :: l,x => record (stamp w (flags e x)) (trace w l (sift e x))

def run (w : ℕ) (I : Type) [Fintype I] [Address I] : (l : List (Layer k)) → Code (Wires k w I l.length)
  | [] => []
  | e :: l => Code.onWires start (stage w I e) ++ Code.onWires later (run w I l)

variable [Fintype I] [Address I] [DecidableEq I]

theorem run_moves (l : List (Layer k)) (x : Rows (k+1) (Bits (Cell w I))) :
    Moves (run w I l) (Sum.elim (Function.uncurry x) 0)
      (Sum.elim (Function.uncurry (x ∘ route l (keys x))) (trace w l (keys x))) := by
  induction l generalizing x with
  | nil => exact .nil _
  | cons e l ih =>
    have hg := ih (x ∘ exchange e (keys x))
    have he : keys (x ∘ exchange e (keys x)) = sift e (keys x) :=
      (sift_exchange e (keys x)).symm
    rw [he] at hg
    exact history_moves (stage_moves e x) hg

omit [DecidableEq I] in
theorem run_length (l : List (Layer k)) :
    (run w I l).length ≤ l.length * (2^k * switchCost w (Fintype.card I)) := by
  induction l with
  | nil => simp [run]
  | cons e l ih =>
    rw [run, List.length_append, Code.length_onWires, Code.length_onWires, List.length_cons,
      Nat.succ_mul, Nat.add_comm _ (2^k * _)]
    exact Nat.add_le_add (stage_length _ _ _) ih

theorem run_depth (l : List (Layer k)) :
    RunsIn (Code.compile (run w I l)) (l.length * switchCost w (Fintype.card I)) := by
  induction l with
  | nil => simp [run]; exact .empty
  | cons e l ih =>
    rw [run, Code.compile_append, Code.compile_onWires, Code.compile_onWires,
      show (e::l).length * switchCost w (Fintype.card I) = switchCost w (Fintype.card I) +
        l.length * switchCost w (Fintype.card I) by rw [List.length_cons, Nat.succ_mul, Nat.add_comm]]
    exact ((stage_depth _ _ _).map _).serial (ih.map _)

end CoulombDynamics.Workspace.Routing
