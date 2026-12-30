module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Cache.Slot
public import CoulombDynamics.Workspace.Borrow.Choice

/-!
# Moving addressed rows into a small cache and restoring them
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Cache

open Execution Borrow Scan

open scoped Classical

variable {I D : Type} {w L : ℕ}

variable [Fintype I] [Address I] [Fintype D] [Address D]

/-- One sweep through the table per cache slot. All sweeps share a prefix
register. A cache slot doubles as the data port of its own sweep. -/
def gather (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] (L : ℕ) :
    Code ((I × D) ⊕ Slots D w L) :=
  (List.finRange L).reverse.flatMap fun i => Code.onWires (withTable i) (swapTable e D)

def classical (e : I ↪ Word w) (f : I → Bits D) (L : ℕ) : Code (Slots D w L) :=
  (List.finRange L).reverse.flatMap fun i => Code.onWires (slot i) (readClassical e f)

theorem gather_length (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] (L : ℕ) :
    (gather e D L).length ≤ L * (Fintype.card I * (10*w+2+5*(3*Fintype.card D))) := by
  refine (flatMap_cost (k:=Fintype.card I * (10*w+2+5*(3*Fintype.card D))) _ (fun i => ?_) _).trans_eq (by simp)
  rw [Code.length_onWires]
  exact swap_length e D

theorem classical_length (e : I ↪ Word w) (f : I → Bits D) (L : ℕ) :
    (classical e f L).length ≤ L * (Fintype.card I * (10*w+2+5*Fintype.card D)) := by
  refine (flatMap_cost (k:=Fintype.card I * (10*w+2+5*Fintype.card D)) _ (fun i => ?_) _).trans_eq (by simp)
  rw [Code.length_onWires]
  exact Scan.classical_length e f

@[simp] theorem work_card (w L : ℕ) : Fintype.card (Work w L) = w+1 := Fintype.card_fin _

theorem slots_card (D : Type) [Fintype D] [Address D] (w L : ℕ) :
    Fintype.card (Slots D w L) = L * (w + Fintype.card D) + (w+1) := by
  simp [Slots,mul_add,add_assoc]

variable [DecidableEq D]

theorem classical_sends (e : I ↪ Word w) (f : I → Bits D) (b : Fin L → Word w) :
    Sends (Code.compile (classical e f L)) (Sum.elim (Function.uncurry b) 0)
      (Sum.elim (Function.uncurry b) (Sum.elim (answer e f b) 0)) := by
  let y := answer e f b
  let run := fun i : Fin L => Code.onWires (slot i) (readClassical e f)
  let state := fun s => buffer b (fill y s)
  have one (i : Fin L) (s : List (Fin L)) (hi : i ∉ s) :
      Moves (run i) (state s) (state (i::s)) := by
    apply Moves.onWires _ _ (slot_rest _ _ _ _)
    dsimp only [state,y]
    rw [slot_input _ _ hi,slot_output]
    by_cases h : b i ∈ Set.range e
    · obtain ⟨a,ha⟩ := h
      rw [answer_hit e f b ha.symm,← ha]
      simpa only [zero_add] using Scan.classical_moves e f a 0
    · rw [answer_miss _ _ _ h]
      exact Scan.classical_illegal e f _ h _
  have all := visit run state one _ (List.nodup_finRange L)
  rw [show state [] = Sum.elim (Function.uncurry b) 0 by
    dsimp only [state,buffer]
    rw [fill_empty,← zero_sum]] at all
  simp only [state,buffer,fill_end] at all
  exact all

variable [DecidableEq I]

/-- Only successful requests need be pairwise distinct. Misses can recur. -/
theorem gather_sends (e : I ↪ Word w) (x : Bits (I × D)) (b : Fin L → Word w)
    (h : ∀ i j a, b i = e a → b j = e a → i = j) :
    Sends (Code.compile (gather e D L)) (Sum.elim x (Sum.elim (Function.uncurry b) 0))
      (Sum.elim (clear e x b)
        (Sum.elim (Function.uncurry b) (Sum.elim (answer e (row x) b) 0))) := by
  let y := answer e (row x) b
  let run := fun i : Fin L => Code.onWires (withTable i) (swapTable e D)
  let state := fun s => Sum.elim (remove e x b s) (buffer b (fill y s))
  have one (i : Fin L) (s : List (Fin L)) (hi : i ∉ s) :
      Moves (run i) (state s) (state (i::s)) := by
    apply Moves.onWires _ _ (table_rest _ _ _ _ _ _)
    dsimp only [state,y]
    rw [table_port _ _ _ _ _ (slot_input _ _ hi),table_port _ _ _ _ _ (slot_output _ _ _ _)]
    by_cases g : b i ∈ Set.range e
    · obtain ⟨a,ha⟩ := g
      rw [answer_hit _ _ _ ha.symm,← write_hit e x b s ha.symm,← ha]
      have hm := swap_moves e a (remove e x b s) (0 : Bits D)
      rw [row_hit e x b h hi ha.symm] at hm
      exact hm
    · rw [answer_miss _ _ _ g,remove_miss _ _ _ _ g]
      exact swap_illegal e _ g _
  have all := visit run state one _ (List.nodup_finRange L)
  rw [show state [] = Sum.elim x (Sum.elim (Function.uncurry b) 0) by
    dsimp only [state,buffer]
    rw [remove_empty,fill_empty,← zero_sum]] at all
  simp only [state,buffer,remove_end,fill_end] at all
  exact all

end CoulombDynamics.Workspace.Cache
