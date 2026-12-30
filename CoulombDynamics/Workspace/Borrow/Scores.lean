module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Suffix

/-!
# Reversible color loads on the original addresses

Only one counter per palette color survives a pass. The counters share
one scratch pool, and the immutable address tests see no electron data.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution
set_option synthInstance.maxSize 4096

abbrev Scores (I : Type) (w : ℕ) := I × Fin w
abbrev ScoreScratch (m w : ℕ) := Network.Extra w 1 ⊕ Routing.Pool m
abbrev ScoreWires (I X : Type) (m w : ℕ) := X ⊕ Scores I w ⊕ ScoreScratch m w

variable {X I V : Type} {m w : ℕ}

def countAt (X : Type) (m w : ℕ) (i : I) : Routing.CountWires X m w ↪ ScoreWires I X m w where
  toFun
    | .inl (.inl j) => .inr (.inl (i,j))
    | .inl (.inr j) => .inr (.inr (.inl j))
    | .inr (.inl j) => .inl j
    | .inr (.inr j) => .inr (.inr (.inr j))
  inj' := by
    rintro ((i|i)|i|i) ((j|j)|j|j) h <;> simp_all

def scoreState (m : ℕ) (x : Bits X) (y : I → Word w) : Bits (ScoreWires I X m w) :=
  triple x (Function.uncurry y) 0

theorem score_view (m : ℕ) (x : Bits X) (y : I → Word w) (i : I) {v : ℕ}
    (hy : y i = digits w v) :
    scoreState m x y ∘ countAt X m w i = Routing.countState w x v := by
  funext j
  rcases j with (j|j)|j|j
  · exact congrFun hy j
  · rfl
  · rfl
  rfl

theorem score_rest (m : ℕ) (x : Bits X) (y z : I → Word w) (i : I)
    (h : ∀ j, j ≠ i → y j = z j) :
    rest (countAt X m w i) (scoreState m x y) = rest (countAt X m w i) (scoreState m x z) := by
  rw [rest_eq_iff]
  rintro (j|⟨j,b⟩|j) hj
  · rfl
  · exact congrFun (h j (by rintro rfl; exact hj ⟨.inl (.inl b),rfl⟩)) b
  rfl

variable [Fintype X] [DecidableEq X] [Fintype I] [Address I] [DecidableEq I] [Fintype V] [Address V]
  (s : I → V → Routing.Guard X m)

def loadWord (w : ℕ) (x : Bits X) (i : I) : Word w := digits w (Routing.loadOf (s i) x)

def countAll (w : ℕ) : Code (ScoreWires I X m w) :=
  sweep fun i => Code.onWires (countAt X m w i) (Routing.countCode w (s i))

omit [DecidableEq I] in
theorem countAll_length (w : ℕ) :
    (countAll s w).length ≤ Fintype.card I * (Fintype.card V * Routing.tickCost m w) := by
  refine (flatMap_cost (k:= Fintype.card V * Routing.tickCost m w) _ (fun i => ?_) (Address.entries _)).trans_eq ?_
  · rw [Code.length_onWires]
    exact Routing.count_length w (s i)
  simp

theorem countAll_moves (w : ℕ) (x : Bits X) :
    Moves (countAll s w) (scoreState m x 0) (scoreState m x (loadWord s w x)) := by
  let f := fun i => Code.onWires (countAt X m w i) (Routing.countCode w (s i))
  let y := loadWord s w x
  have hh (l : List I) (hl : l.Nodup) (t : I → Word w)
      (ht : ∀ j, t j = if j ∈ l then 0 else y j) :
      Moves (sequential f l) (scoreState m x t) (scoreState m x y) := by
    induction l generalizing t with
    | nil =>
      have he : t = y := by funext i; simp [ht]
      rw [he]; exact Moves.nil _
    | cons i l ih =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
      let u := fun j => if j ∈ l then 0 else y j
      have ht₀ : t i = digits w 0 := by simp [ht]
      have hu : u i = digits w (Routing.loadOf (s i) x) := by
        simp [u,hi,y,loadWord]
      rw [sequential,List.flatMap_cons]
      refine Moves.append ?_ (ih hl u (fun _ => rfl))
      apply Moves.onWires
      · rw [score_view _ _ _ _ ht₀,score_view _ _ _ _ hu]
        exact Routing.count_moves _ _ _
      apply score_rest
      exact fun j hj => by simp [u,ht,hj]
  exact hh (Address.entries _) (Address.nodup _) 0 (by simp)

theorem scoreScratch_bound (m w : ℕ) :
    Fintype.card (ScoreScratch m w) ≤ 24*w^2+133*w+12+(m+2) := by
  rw [Fintype.card_sum]
  exact Nat.add_le_add (Network.extra_card w 1) (by simp [Routing.Pool]; omega)

end CoulombDynamics.Workspace.Borrow
