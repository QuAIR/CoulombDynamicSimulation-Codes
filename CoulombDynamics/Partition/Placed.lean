module

public import CoulombDynamics.Partition.Moves
public import CoulombDynamics.Partition.ControlledError

/-!
# Embedding a procedure into a routed workspace

The exterior can depend on the coherent key and the spectators. On a
fixed key, its contents are independent of the active input data.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Procedure

open Execution Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {D W α β γ κ : Type} (f : D ↪ W) (p : Procedure D)

def placement : D ⊕ p.Aux ↪ W ⊕ p.Aux :=
  Function.Embedding.sumMap f (Function.Embedding.refl _)

def place : Procedure W where
  Aux := p.Aux
  program := Program.onWires (placement f p) p.program

variable [DecidableEq D] [DecidableEq W] {v a : ℕ} {p}

theorem Fits.place (hp : p.Fits v a) : (place f p).Fits v a :=
  ⟨hp.memory,by simp only [Procedure.place,Program.length_onWires]; exact hp.length,
    hp.depth.map _⟩

omit [DecidableEq D] [DecidableEq W] in
theorem outside_pad (p : Procedure D) (x y : Bits W) :
    rest (placement f p) (pad W _ x) = rest (placement f p) (pad W _ y) ↔
      rest f x = rest f y := by
  rw [rest_eq_iff,rest_eq_iff]
  constructor
  · intro h i hi
    apply h (.inl i)
    rintro ⟨j|j,hj⟩
    · exact hi ⟨j,Sum.inl.inj hj⟩
    cases hj
  rintro h (i|i) hi
  · apply h i
    rintro ⟨j,rfl⟩
    exact hi ⟨.inl j,rfl⟩
  rfl

variable [Fintype D] [Fintype W]

theorem Idle.place (hp : p.Idle) : (place f p).Idle := Sends.onWires _ hp rfl

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype κ] [DecidableEq κ] {d : β ↪ Bits D} {A : Matrix β β ℂ} {ε : ℝ}

theorem Acts.place (hp : p.Acts d A ε) (e : α ↪ Bits W) (r : α ≃ β × γ)
    (hv : ∀ x, e x ∘ f = d (r x).1)
    (hs : ∀ x y, (r x).2 = (r y).2 → rest f (e x) = rest f (e y)) :
    (Procedure.place f p).Acts e (Subsystem.inflate r A) ε := by
  refine (CleanMap.place_error (placement f p) (e.trans (pad W p.Aux))
    (d.trans (pad D p.Aux)) r ?_ ?_ p.program A).trans hp
  · intro x
    funext i
    rcases i with i|i
    · exact congrFun (hv x) i
    rfl
  intro x y h
  exact (outside_pad f p _ _).mpr (hs x y h)

theorem conditioned (p : Procedure D) (e : (α × κ) ↪ Bits W)
    (hs : ∀ x y, rest f (e x) = rest f (e y) → x.2 = y.2)
    (B : κ → Matrix α α ℂ) (hε : 0 ≤ ε)
    (h : ∀ z, (place f p).Acts (CleanMap.fixed e z) (B z) ε) :
    (place f p).Acts e (blockDiagonal B) ε := by
  refine CleanMap.controlled_error (placement f p) (e.trans (pad W p.Aux)) ?_
    p.program B hε h
  intro x y hxy
  exact hs x y ((outside_pad f p _ _).mp hxy)

end CoulombDynamics.Partition.Procedure
