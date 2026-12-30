module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Directory
public import CoulombDynamics.Workspace.Routing.Across

/-!
# Swapping a matching of dynamically selected record fields

Every candidate uses fixed physical endpoints. The keys are read-only.
Only the enabled candidates must have disjoint endpoints. This permits
the same unpaired record to have several possible destination rows.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution

variable {A B C I X : Type} {m : ℕ}

structure Patch (C A B : Type) where
  src : C → A
  dst : C → B
  unique : ∀ i j, src i = src j → dst i = dst j → i = j

namespace Patch

abbrev Bus (A B I : Type) := (A × I) ⊕ (B × I)
abbrev Lines (A B I X : Type) (m : ℕ) := Routing.ControlledWires (Bus A B I) X m

def rows (x : A → Bits I) (y : B → Bits I) : Bits (Bus A B I) :=
  Sum.elim (Function.uncurry x) (Function.uncurry y)

def wires (m : ℕ) (z : Bits X) (x : A → Bits I) (y : B → Bits I) : Bits (Lines A B I X m) :=
  triple (rows x y) z 0

variable (p : Patch C A B)

def cell (I : Type) (i : C) : I ⊕ I ↪ Bus A B I where
  toFun
    | .inl j => .inl (p.src i,j)
    | .inr j => .inr (p.dst i,j)
  inj' := by rintro (i|i) (j|j) h <;> simp_all

variable [Fintype I] [Address I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X] (g : C → Routing.Guard X m)

def switch (I : Type) [Fintype I] [Address I] (i : C) : Code (Lines A B I X m) :=
  (g i).control (Code.onWires (p.cell I i) (Routing.swapRows I))

def AllClear (z : Bits X) : Prop :=
  ∀ i j, (g i).bit z = 1 → (g j).bit z = 1 → i ≠ j → p.src i ≠ p.src j ∧ p.dst i ≠ p.dst j

theorem swap_cell (i : C) (x : A → Bits I) (y : B → Bits I) :
    Moves (Code.onWires (p.cell I i) (Routing.swapRows I)) (rows x y)
      (rows (Function.update x (p.src i) (y (p.dst i)))
        (Function.update y (p.dst i) (x (p.src i)))) := by
  apply Moves.onWires
  · convert Routing.swapRows_moves (x (p.src i)) (y (p.dst i)) using 1 <;>
      funext j <;> rcases j with j|j <;> simp [rows,cell,Function.uncurry]
  rw [rest_eq_iff]
  rintro (⟨a,j⟩|⟨b,j⟩) h
  · have he : a ≠ p.src i := by rintro rfl; exact h ⟨.inl j,rfl⟩
    exact congrFun (Function.update_of_ne he _ _) j
  have he : b ≠ p.dst i := by rintro rfl; exact h ⟨.inr j,rfl⟩
  exact congrFun (Function.update_of_ne he _ _) j

theorem matching (z : Bits X) (ha : p.AllClear g z) (l : List C) (hl : l.Nodup)
    (x u : A → Bits I) (y v : B → Bits I)
    (hm : ∀ i ∈ l, (g i).bit z = 1 → u (p.src i) = y (p.dst i) ∧ v (p.dst i) = x (p.src i))
    (hs : ∀ a, (∀ i ∈ l, (g i).bit z = 1 → a ≠ p.src i) → u a = x a)
    (ht : ∀ b, (∀ i ∈ l, (g i).bit z = 1 → b ≠ p.dst i) → v b = y b) :
    Moves (sequential (p.switch g I) l) (wires m z x y) (wires m z u v) := by
  induction l generalizing x y with
  | nil =>
    have h₁ : u = x := funext fun a => hs a (by simp)
    have h₂ : v = y := funext fun b => ht b (by simp)
    rw [h₁,h₂]
    exact Moves.nil _
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [sequential,List.flatMap_cons]
    by_cases h : (g i).bit z = 1
    · refine ((g i).active z h (p.swap_cell i x y)).append (ih hl _ _ ?_ ?_ ?_)
      · intro j hj he
        obtain ⟨hs,ht⟩ := ha j i he h (by rintro rfl; contradiction)
        rw [Function.update_of_ne hs,Function.update_of_ne ht]
        exact hm _ (List.mem_cons_of_mem _ hj) he
      · intro a hne
        by_cases he : a = p.src i
        · rw [he,Function.update_self]
          exact (hm _ List.mem_cons_self h).1
        rw [Function.update_of_ne he]
        apply hs
        rintro j hj hg
        rcases List.mem_cons.mp hj with rfl|hj
        · exact he
        exact hne j hj hg
      intro a hne
      by_cases he : a = p.dst i
      · rw [he,Function.update_self]
        exact (hm _ List.mem_cons_self h).2
      rw [Function.update_of_ne he]
      apply ht
      rintro j hj hg
      rcases List.mem_cons.mp hj with rfl|hj
      · exact he
      exact hne j hj hg
    refine ((g i).idle z h _ _).append (ih hl _ _ ?_ ?_ ?_)
    · exact fun j hj => hm _ (List.mem_cons_of_mem _ hj)
    · exact fun a hne => hs a (by simpa [h] using hne)
    exact fun a hne => ht a (by simpa [h] using hne)

def circuit [Fintype C] [Address C] (I : Type) [Fintype I] [Address I] := sweep (p.switch g I)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem circuit_length [Fintype C] [Address C] (I : Type) [Fintype I] [Address I] :
    (p.circuit g I).length ≤ Fintype.card C * (4*m+2+5*(3*Fintype.card I)) := by
  have hh (i : C) : (p.switch g I i).length ≤ 4*m+2+5*(3*Fintype.card I) := by
    refine ((g i).control_length _).trans ?_
    rw [Code.length_onWires]
    gcongr
    exact Routing.swapRows_length I
  exact (flatMap_cost _ hh (Address.entries _)).trans_eq (by simp)

end Patch
end CoulombDynamics.Workspace.Borrow
