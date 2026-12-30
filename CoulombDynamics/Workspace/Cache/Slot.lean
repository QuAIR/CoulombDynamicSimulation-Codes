module

public import CoulombDynamics.Workspace.Cache.State

/-!
# Physical ports and untouched cache rows
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Cache

open Execution Borrow Scan

open scoped Classical

variable {I D : Type} {w L : ℕ}

open Function.Embedding

variable {A : Type}

def slot (i : Fin L) : Port D w ↪ Slots D w L where
  toFun
    | .inl d => .inr (.inl (i,d))
    | .inr (.inl t) => .inl (i,t)
    | .inr (.inr u) => .inr (.inr u)
  inj' := by
    rintro (d|t|u) (e|v|z) h <;> simp_all

def withTable (i : Fin L) : Port (A ⊕ D) w ↪ A ⊕ Slots D w L :=
  (Equiv.sumAssoc A D (CheckWires w)).toEmbedding.trans (sumMap (Function.Embedding.refl A) (slot i))

theorem slot_input (b : Fin L → Word w) (y : Bits (Fin L × D))
    {s : List (Fin L)} {i : Fin L} (hi : i ∉ s) :
    buffer b (fill y s) ∘ slot i = triple 0 (b i) 0 := by
  funext t
  rcases t with d|t|u
  · change fill y s (i,d) = 0
    simp [fill,hi]
  · rfl
  · rfl

theorem slot_output (b : Fin L → Word w) (y : Bits (Fin L × D))
    (s : List (Fin L)) (i : Fin L) :
    buffer b (fill y (i::s)) ∘ slot i = triple (row y i) (b i) 0 := by
  funext t
  rcases t with d|t|u
  · change fill y (i::s) (i,d) = y (i,d)
    simp [fill]
  · rfl
  · rfl

theorem slot_rest (b : Fin L → Word w) (y : Bits (Fin L × D))
    (s : List (Fin L)) (i : Fin L) :
    rest (slot i) (buffer b (fill y (i::s))) = rest (slot i) (buffer b (fill y s)) := by
  rw [rest_eq_iff]
  rintro (t|⟨j,d⟩|u) h
  · rfl
  · have hne : j ≠ i := by rintro rfl; exact h ⟨.inl d,rfl⟩
    change fill y (i::s) (j,d) = fill y s (j,d)
    simp [fill,hne]
  · rfl

theorem table_port (b : Fin L → Word w) (x : Bits A) (y : Bits (Fin L × D))
    (i : Fin L) (u : Bits D) (h : buffer b y ∘ slot i = triple u (b i) 0) :
    Sum.elim x (buffer b y) ∘ withTable i = triple (Sum.elim x u) (b i) 0 := by
  funext t
  rcases t with (d|e)|t|j
  · rfl
  · exact congrFun h (.inl e)
  · rfl
  · rfl

theorem table_rest (b : Fin L → Word w) (y : Bits (Fin L × D))
    (s : List (Fin L)) (i : Fin L) (x x' : Bits A) :
    rest (withTable i) (Sum.elim x' (buffer b (fill y (i::s)))) =
      rest (withTable i) (Sum.elim x (buffer b (fill y s))) := by
  rw [rest_eq_iff]
  rintro (a|t) h
  · exact False.elim (h ⟨.inl (.inl a),rfl⟩)
  refine (rest_eq_iff _ _ _).mp (slot_rest b y s i) t ?_
  rintro ⟨z,rfl⟩
  apply h
  rcases z with d|z
  · exact ⟨.inl (.inr d),rfl⟩
  · exact ⟨.inr z,rfl⟩

theorem visit {A : Type} [Fintype A] [DecidableEq A] (p : Fin L → Code A)
    (f : List (Fin L) → Bits A)
    (h : ∀ i s, i ∉ s → Moves (p i) (f s) (f (i::s))) (s : List (Fin L)) (hs : s.Nodup) :
    Moves (s.reverse.flatMap p) (f []) (f s) := by
  induction s with
  | nil => exact Moves.nil _
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton]
    exact (ih hs).append (h i s hi)

end CoulombDynamics.Workspace.Cache
