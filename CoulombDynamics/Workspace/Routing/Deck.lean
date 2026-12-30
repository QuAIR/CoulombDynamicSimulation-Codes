module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Switch

/-!
# Parallel execution of a complete comparison layer
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow

variable {k w : ℕ} {I : Type}

abbrev Data (k w : ℕ) (I : Type) := Index (k+1) × Cell w I
abbrev Bank (k w : ℕ) := Index k × Aux w
abbrev Deck (k w : ℕ) (I : Type) := Data k w I ⊕ Bank k w

def atPair (e : Layer k) (i : Index k) : Switch w I ↪ Deck k w I where
  toFun
    | .inl (.inl a) => .inl (e (.inl i),a)
    | .inl (.inr a) => .inl (e (.inr i),a)
    | .inr b => .inr (i,b)
  inj' := by
    rintro ((a|a)|b) ((c|c)|d) h <;> simp_all

theorem atPair_apart (e : Layer k) (i j : Index k) (h : i ≠ j) :
    Apart (atPair (w:=w) (I:=I) e i) (atPair e j) := by
  rintro ((a|a)|b) ((c|c)|d) <;> simp [atPair,h]

def keys (x : Rows k (Bits (Cell w I))) : Rows k ℕ := fun i => value (key (x i))

def stamp (w : ℕ) (f : Rows k Bit) : Bits (Bank k w) :=
  fun i => decision w (f i.1) i.2

variable [Fintype I] [Address I]

def stage (w : ℕ) (I : Type) [Fintype I] [Address I] (e : Layer k) : Code (Deck k w I) :=
  across (atPair e) (fun _ => switching w I)

theorem stage_length (w : ℕ) (I : Type) [Fintype I] [Address I] (e : Layer k) :
    (stage w I e).length ≤ 2^k * switchCost w (Fintype.card I) := by
  simpa only [stage,Index, Fintype.card_fin] using
    across_length (atPair e) (fun _ => switching w I) (fun _ => switching_length w I)

variable [DecidableEq I]

theorem stage_depth (w : ℕ) (I : Type) [Fintype I] [Address I] [DecidableEq I] (e : Layer k) :
    RunsIn (Code.compile (stage w I e)) (switchCost w (Fintype.card I)) :=
  across_depth _ _ (atPair_apart e) (fun _ => switching_length w I)

theorem stage_moves (e : Layer k) (x : Rows (k+1) (Bits (Cell w I))) :
    Moves (stage w I e) (Sum.elim (Function.uncurry x) 0)
      (Sum.elim (Function.uncurry (x ∘ exchange e (keys x))) (stamp w (flags e (keys x)))) := by
  apply across_moves _ _ (atPair_apart e)
  · intro i
    have hm := switching_moves (x (e (.inl i))) (x (e (.inr i)))
    dsimp only at hm
    convert hm using 1
    · funext j
      rcases j with (j|j)|j <;> rfl
    funext j
    rcases j with (j|j)|j
    · simp only [Function.comp_apply, atPair, Function.Embedding.coeFn_mk,
        Sum.elim_inl, Function.uncurry_apply_pair, exchange_low, flags, keys]
      split <;> rename_i ht <;> simp [ht]
    · simp only [Function.comp_apply, atPair, Function.Embedding.coeFn_mk,
        Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair, exchange_high, flags, keys]
      split <;> rename_i ht <;> simp [ht]
    rfl
  rintro (⟨i,a⟩|⟨i,b⟩) h
  · obtain ⟨i|i,rfl⟩ := e.surjective i
    · exact False.elim (h i ⟨.inl (.inl a),rfl⟩)
    exact False.elim (h i ⟨.inl (.inr a),rfl⟩)
  exact False.elim (h i ⟨.inr b,rfl⟩)

end CoulombDynamics.Workspace.Routing
