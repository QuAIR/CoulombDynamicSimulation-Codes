module

public import CoulombDynamics.Uniform.Stream.InputRows
public import CoulombDynamics.Uniform.Stream.PacedClustered

/-!
# The clustered reader with initial and final passes
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Cluster

open Execution Model Returns Returns.Streaming Rotation

open Preparation
open FinalTime (operationBits operationError)
open Returns.Example

variable {α β W : Type} {n m g C L d k R : ℕ} {r : Overhead} {P : Parameters}
    {ε h a : ℝ} {B : Board n m g C L d r} {hn : 1 ≤ n} {q : Packet C L d}

theorem passes_nonempty {l : Timeline W} (p : Program W)
    (hp : ∀ z ∈ l, 1 ≤ z.gates.length) :
    ∀ z ∈ passes p l, 1 ≤ z.gates.length := by
  have h : ∀ z ∈ afterRows p l, 1 ≤ z.gates.length := by
    induction l with
    | nil => simp [afterRows]
    | cons z l ih =>
      rw [afterRows]
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · rw [List.length_append]
        exact (hp z List.mem_cons_self).trans (Nat.le_add_right _ _)
      exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) y hy
  unfold passes
  generalize afterRows p l = t at *
  cases t with
  | nil => simp [beforeRows]
  | cons z t =>
    rw [beforeRows]
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [List.length_append]
      exact (h z List.mem_cons_self).trans (Nat.le_add_left _ _)
    exact h y (List.mem_cons_of_mem _ hy)

/-- Consumers that ignore delimiters receive the ordinary physical
gate word. The controller still counts the delimiters. -/
def onHit (f : β → α → β) (v : β) : Option α → β
  | none => v
  | some x => f v x

theorem onHit_eq (f : β → α → β) (l : List (Option α)) (v : β) :
    l.foldl (onHit f) v = (l.filterMap id).foldl f v := by
  induction l generalizing v with
  | nil => rfl
  | cons z l ih =>
    cases z <;> simp only [List.foldl_cons,List.filterMap_cons,id_eq,onHit,ih]

theorem spend_gates (f : β → Gate W → β) (v : β) (i : W) (b k : ℕ) :
    spend i (fun y (a : Entry W b) => f y (Rotation.read a).gate) k v =
      (Rotation.run (blank i b k)).foldl f v := by
  rw [spend_eq,Rotation.run,Code.compile,List.foldl_map,List.foldl_map]

def passWidth (r : Overhead) (L : ℕ) := operationBits (pacedBudget r) L+1

def passGate (B : Board n m g C L d r) (hn : 1 ≤ n) : Program (Board.Extra n m g L r) :=
  Rotation.run (blank (Paced.first hn B.hm) (passWidth r L) (slots C n))

/-- Stop exactly at cut i. The trailer is included only when the
last period is complete. The empty prefix performs no operation. -/
def readCut (B : Board n m g C L d r) (hn : 1 ≤ n) (q : Packet C L d)
    (k R i : ℕ) (f : β → Gate (Board.Extra n m g L r) → β) (v : β) :=
  let b := passWidth r L
  let w := Paced.first (g:=g) (W:=Fin (r L+1)) hn B.hm
  let sweep := spend w (fun y (a : Entry (Board.Extra n m g L r) b) =>
    f y (Rotation.read a).gate) (slots C n)
  if i = 0 then v else
    let y := B.pacedAtCut hn R b (fun s t =>
      onHit f s (t.map fun j => (Rotation.read j).gate)) (sweep v) q i
    if i = k*(R+1) then sweep y else y

def PrefixReader (B : Board n m g C L d r) (hn : 1 ≤ n) (q : Packet C L d)
    (k R : ℕ) (l : Run n m g (r L+1)) : Prop :=
  ∀ i ≤ k*(R+1), ∀ {β : Type} (f : β → Gate (Board.Extra n m g L r) → β) (v : β),
    readCut B hn q k R i f v = (Timeline.word (l.take i)).foldl f v

theorem readCut_eq {l : Run n m g (r L+1)} (he : l.length = k*(R+1))
    (hx : ∀ i ≤ k*(R+1), ∀ {β : Type}
      (f : β → Option (Gate (Board.Extra n m g L r)) → β) (v : β),
      B.pacedAtCut hn R (passWidth r L)
        (fun s t => f s (t.map fun j => (Rotation.read j).gate)) v q i =
        (marked (l.take i)).foldl f v) :
    PrefixReader B hn q k R (passes (passGate B hn) l) := by
  intro i hi β f v
  by_cases h₀ : i = 0
  · subst i
    simp [readCut]
  simp only [readCut,h₀,↓reduceIte,spend_gates,hx i hi (onHit f),onHit_eq,erase_marks]
  by_cases hj : i = k*(R+1)
  · have hl : l ≠ [] := by
      intro h
      rw [h,List.length_nil] at he
      omega
    have ht : (passes (passGate B hn) l).length ≤ i := by
      rw [← Timeline.length_gaps,passes_gaps,Timeline.length_gaps]
      omega
    rw [ite_eq_left hj,List.take_of_length_le (show l.length ≤ i by omega),
      List.take_of_length_le ht,passes_word _ _ hl,List.foldl_append,List.foldl_append]
    rfl
  rw [ite_eq_right hj,passes_take _ _ (by omega) (by omega),List.foldl_append]
  rfl

end CoulombDynamics.Uniform.Clock.Cluster
