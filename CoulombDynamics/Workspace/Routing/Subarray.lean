module

public import CoulombDynamics.Workspace.Routing.Stable
public import CoulombDynamics.Workspace.Routing.Fuse

/-!
# Reusing one scratch bank across two independently routed subarrays
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

set_option synthInstance.maxSize 2048

open Execution Borrow

variable {n u m w : ℕ} {I X : Type}

def subarray (e : Fin u ↪ Fin n) : ArrayWires u I X m w ↪ ArrayWires n I X m w where
  toFun
    | .inl (i,a) => .inl (e i,a)
    | .inr j => .inr j
  inj' := by rintro (⟨i,a⟩|i) (⟨j,b⟩|j) h <;> simp_all [e.injective.eq_iff]

def leftAddr (hu : u ≤ n) : Fin u ↪ Fin n :=
  Function.Embedding.inl.trans (splitAt hu).toEmbedding

def rightAddr (hu : u ≤ n) : Fin (n-u) ↪ Fin n :=
  Function.Embedding.inr.trans (splitAt hu).toEmbedding

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

theorem subarray_moves (e : Fin u ↪ Fin n) {q : Code (ArrayWires u I X m w)}
    {z : Bits X} {x y : Fin n → Bits I}
    (h : Moves q (arrayState m w z (x ∘ e)) (arrayState m w z (y ∘ e)))
    (h₀ : ∀ i, i ∉ Set.range e → y i = x i) :
    Moves (Code.onWires (subarray e) q) (arrayState m w z x) (arrayState m w z y) := by
  apply Moves.onWires
  · convert h using 1 <;> funext i <;> rcases i with ⟨i,a⟩|i <;> rfl
  rw [rest_eq_iff]
  rintro (⟨i,a⟩|i) hi
  · have he : i ∉ Set.range e := by rintro ⟨j,rfl⟩; exact hi ⟨.inl (j,a),rfl⟩
    exact congrFun (h₀ i he) a
  rfl

theorem halves_moves (hu : u ≤ n) {z : Bits X}
    {c : Code (ArrayWires u I X m w)} {d : Code (ArrayWires (n-u) I X m w)}
    {p : Equiv.Perm (Fin u)} {q : Equiv.Perm (Fin (n-u))}
    (hc : ∀ x, Moves c (arrayState m w z x) (arrayState m w z (x ∘ p)))
    (hd : ∀ x, Moves d (arrayState m w z x) (arrayState m w z (x ∘ q)))
    (x : Fin n → Bits I) :
    Moves (Code.onWires (subarray (leftAddr hu)) c ++ Code.onWires (subarray (rightAddr hu)) d)
      (arrayState m w z x) (arrayState m w z (x ∘ stitch hu p q)) := by
  let y := x ∘ stitch hu p (Equiv.refl _)
  have h₁ : Moves (Code.onWires (subarray (leftAddr hu)) c)
      (arrayState m w z x) (arrayState m w z y) := by
    apply subarray_moves
    · have he : y ∘ leftAddr hu = (x ∘ leftAddr hu) ∘ p := by
        funext i
        change x (stitch hu p (Equiv.refl _) (firstAt hu i)) = _
        rw [stitch_first]
        rfl
      rw [he]
      exact hc _
    intro i
    induction i using split_cases hu with
    | h₁ j => exact fun h => False.elim (h ⟨j,rfl⟩)
    | h₂ j => simp [y]
  refine h₁.append ?_
  apply subarray_moves
  · have he : (x ∘ stitch hu p q) ∘ rightAddr hu = (y ∘ rightAddr hu) ∘ q := by
      funext i
      change x (stitch hu p q (lastAt hu i)) =
        x (stitch hu p (Equiv.refl _) (lastAt hu (q i)))
      rw [stitch_last,stitch_last]
      rfl
    rw [he]
    exact hd _
  intro i
  induction i using split_cases hu with
  | h₁ j => simp [y]
  | h₂ j => exact fun h => False.elim (h ⟨j,rfl⟩)

end CoulombDynamics.Workspace.Routing
