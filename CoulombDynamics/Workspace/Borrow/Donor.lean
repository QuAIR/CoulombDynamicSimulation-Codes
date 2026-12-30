module

public import CoulombDynamics.Workspace.Borrow.Minus

/-!
# Borrowing from a donor pair among spectator wires

Two entire records are selected by a wire embedding. The scratch register
may be shared among successive donors. The proof works on amplitudes
for each assignment of all wires outside the donor and scratch register.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix

variable {w : ℕ} {U W : Type}

def exchangeAt (e : Pair w ↪ W) (x : Bits W) : Bits W :=
  overwrite e (x ∘ e ∘ Sum.swap) x

theorem exchangeAt_twice (e : Pair w ↪ W) : Function.Involutive (exchangeAt e) := by
  intro x
  apply bits_ext e
  · simp only [exchangeAt, overwrite_comp]
    funext i
    simp [Function.comp_apply]
  simp only [exchangeAt, rest_overwrite]

def Negative (e : Pair w ↪ W) (ψ : Bits W → ℂ) : Prop :=
  ∀ x, ψ (exchangeAt e x) = -ψ x

def ZeroOn (e : U ↪ W) (ψ : Bits W → ℂ) : Prop := ∀ i, ZeroAt (e i) ψ

def attach (e : Pair w ↪ W) (s : Fin (w+1) ↪ W) (h : Apart e s) : Bus w ↪ W where
  toFun
    | .inl i => e (.inl i)
    | .inr (.inl i) => e (.inr i)
    | .inr (.inr j) => s j
  inj' := by
    rintro (i|i|i) (j|j|j) he
    · exact congrArg Sum.inl (Sum.inl.inj (e.injective he))
    · cases e.injective he
    · exact False.elim (h _ _ he)
    · cases e.injective he
    · exact congrArg (fun i => Sum.inr (Sum.inl i)) (Sum.inr.inj (e.injective he))
    · exact False.elim (h _ _ he)
    · exact False.elim (h _ _ he.symm)
    · exact False.elim (h _ _ he.symm)
    · exact congrArg (fun i => Sum.inr (Sum.inr i)) (s.injective he)

theorem attach_inl (e : Pair w ↪ W) (s : Fin (w+1) ↪ W) (h : Apart e s)
    (z : Bits (Bus w)) (x : Bits W) (i : Fin w) :
    overwrite (attach e s h) z x (e (.inl i)) = z (.inl i) :=
  overwrite_inside (attach e s h) z x (.inl i)

theorem attach_inr (e : Pair w ↪ W) (s : Fin (w+1) ↪ W) (h : Apart e s)
    (z : Bits (Bus w)) (x : Bits W) (i : Fin w) :
    overwrite (attach e s h) z x (e (.inr i)) = z (.inr (.inl i)) :=
  overwrite_inside (attach e s h) z x (.inr (.inl i))

theorem attach_flag (e : Pair w ↪ W) (s : Fin (w+1) ↪ W) (h : Apart e s)
    (z : Bits (Bus w)) (x : Bits W) (i : Fin (w+1)) :
    overwrite (attach e s h) z x (s i) = z (flagWire i) :=
  overwrite_inside (attach e s h) z x (flagWire i)

theorem exchange_attach (e : Pair w ↪ W) (s : Fin (w+1) ↪ W) (h : Apart e s)
    (z : Bits (Bus w)) (x : Bits W) :
    exchangeAt e (overwrite (attach e s h) z x) =
      overwrite (attach e s h) (exchangeBits z) x := by
  apply bits_ext (attach e s h)
  · rw [overwrite_comp]
    funext i
    rcases i with i|i|i
    · change exchangeAt e _ (e (.inl i)) = _
      rw [exchangeAt, overwrite_inside]
      exact attach_inr _ _ _ _ _ _
    · change exchangeAt e _ (e (.inr i)) = _
      rw [exchangeAt, overwrite_inside]
      exact attach_inl _ _ _ _ _ _
    change exchangeAt e _ (s i) = _
    rw [exchangeAt, overwrite_outside _ _ _ (fun ⟨j,hj⟩ => h j i hj)]
    exact attach_flag _ _ _ _ _ _
  rw [rest_overwrite, rest_eq_iff]
  intro i hi
  have he : i ∉ Set.range e := by
    rintro ⟨j|j,rfl⟩
    · exact hi ⟨.inl j,rfl⟩
    exact hi ⟨.inr (.inl j),rfl⟩
  rw [exchangeAt, overwrite_outside _ _ _ he, overwrite_outside _ _ _ hi]

theorem ready_at {e : Pair w ↪ W} {s : Fin (w+1) ↪ W} (h : Apart e s) {ψ : Bits W → ℂ}
    (he : Negative e ψ) (hs : ZeroOn s ψ) (x : Bits W) :
    Ready (fun z => ψ (overwrite (attach e s h) z x)) := by
  refine ⟨fun z => ?_,fun i z hz => hs i _ ?_⟩
  · dsimp only
    rw [← exchange_attach, he]
  rw [attach_flag]
  exact hz

def borrow (t : Fin w) {e : Pair w ↪ W} {s : Fin (w+1) ↪ W} (h : Apart e s) : Code W :=
  Code.onWires (attach e s h) (extract t)

theorem borrow_cost (t : Fin w) {e : Pair w ↪ W} {s : Fin (w+1) ↪ W} (h : Apart e s) :
    (borrow t h).length ≤ 125*w^2 + 86*w + 4 := by
  rw [borrow, Code.length_onWires]
  exact extract_cost t

variable [Fintype W] [DecidableEq W]

theorem borrow_clean (t : Fin w) {e : Pair w ↪ W} {s : Fin (w+1) ↪ W}
    (h : Apart e s) {ψ : Bits W → ℂ} (he : Negative e ψ) (hs : ZeroOn s ψ) :
    ZeroAt (e (.inl t)) (Code.eval (borrow t h) *ᵥ ψ) ∧
      ZeroOn s (Code.eval (borrow t h) *ᵥ ψ) := by
  rw [borrow, Code.eval_onWires]
  constructor
  · intro x hx
    rw [place_mulVec]
    exact (extract_clean t (ready_at h he hs x)).1 (x ∘ attach e s h) hx
  intro i x hx
  rw [place_mulVec]
  exact (extract_clean t (ready_at h he hs x)).2 i (x ∘ attach e s h) hx

end CoulombDynamics.Workspace.Borrow
