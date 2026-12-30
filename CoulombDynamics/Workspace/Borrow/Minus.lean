module

public import CoulombDynamics.Workspace.Borrow.Reduction

/-!
# From exchange to a negative flip eigenstate

A column identity on every unequal basis pair lifts to the whole
antisymmetric subspace. Equal inputs vanish by antisymmetry.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix

variable {W : Type} [Fintype W] [DecidableEq W] {w : ℕ}

theorem Moves.column {p : Code W} {x y : Bits W} (h : Moves p x y) (z : Bits W) :
    Code.eval p z x = ket y z := by
  simpa using congrFun h.eval z

theorem moves_minus {p : Code W} {t : W} (σ : Equiv.Perm (Bits W))
    {ψ : Bits W → ℂ} (h : ∀ x, ψ (σ x) = -ψ x)
    (hm : ∀ x, ψ x ≠ 0 → ∃ y, Moves p x y ∧ Moves p (σ x) (reversedBit t y)) :
    MinusAt t (Code.eval p *ᵥ ψ) := by
  intro z
  change (Code.eval p *ᵥ ψ) (reversedBit t z) = _
  simp only [mulVec, dotProduct, ← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp σ (fun x => Code.eval p (reversedBit t z) x * ψ x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h]
  by_cases hx : ψ x = 0
  · simp [hx]
  obtain ⟨y,hy,hs⟩ := hm x hx
  rw [hy.column, hs.column]
  simp only [ket_apply, (reversedBit_twice t).injective.eq_iff, mul_neg]

theorem moves_zero {p : Code W} {t : W} {ψ : Bits W → ℂ}
    (h : ∀ x, ψ x ≠ 0 → ∃ y, Moves p x y ∧ y t = 0) :
    ZeroAt t (Code.eval p *ᵥ ψ) := by
  intro z hz
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : ψ x = 0
  · rw [hx,mul_zero]
  obtain ⟨y,hy,he⟩ := h x hx
  have hne : z ≠ y := fun e => hz ((congrFun e t).trans he)
  change Code.eval p z x * ψ x = 0
  rw [hy.column, ket_apply, ite_eq_right hne, zero_mul]

theorem zero_clearMinus {t j : W} (h : j ≠ t) {ψ : Bits W → ℂ} (hj : ZeroAt j ψ) :
    ZeroAt j (Code.eval (clearMinus t) *ᵥ ψ) := by
  intro z hz
  have he (b : Bit) : line t z ψ b = 0 := hj _ (by rw [Function.update_of_ne h]; exact hz)
  rw [clearMinus_apply, he, he]
  simp

def exchangeBits (z : Bits (Bus w)) : Bits (Bus w)
  | .inl i => z (.inr (.inl i))
  | .inr (.inl i) => z (.inl i)
  | .inr (.inr j) => z (.inr (.inr j))

theorem exchangeBits_twice : Function.Involutive (@exchangeBits w) := by
  intro z
  funext i
  rcases i with i|i|i <;> rfl

theorem exchange_triple (x y : Word w) (z : Word (w+1)) :
    exchangeBits (triple x y z) = triple y x z := by
  funext i
  rcases i with i|i|i <;> rfl

def flagWire (i : Fin (w+1)) : Bus w := .inr (.inr i)

def Ready (ψ : Bits (Bus w) → ℂ) : Prop :=
  (∀ x, ψ (exchangeBits x) = -ψ x) ∧ ∀ i : Fin (w+1), ZeroAt (flagWire i) ψ

theorem Ready.support {ψ : Bits (Bus w) → ℂ} (h : Ready ψ) (z : Bits (Bus w)) (hz : ψ z ≠ 0) :
    ∃ x y : Word w, x ≠ y ∧ z = triple x y 0 := by
  let x : Word w := fun i => z (.inl i)
  let y : Word w := fun i => z (.inr (.inl i))
  have he : z = triple x y 0 := by
    funext i
    rcases i with i|i|i
    · rfl
    · rfl
    exact not_not.mp (fun hne => hz (h.2 i z hne))
  refine ⟨x,y,?_,he⟩
  intro hxy
  have ht : exchangeBits z = z := by rw [he, exchange_triple, hxy]
  have ha := h.1 z
  rw [ht] at ha
  exact hz (by linear_combination (norm := ring) ha / 2)

theorem prepare_minus (t : Fin w) {ψ : Bits (Bus w) → ℂ} (h : Ready ψ) :
    MinusAt (.inl t) (Code.eval (prepare t) *ᵥ ψ) := by
  refine moves_minus (exchangeBits_twice.toPerm _) h.1 ?_
  intro z hz
  obtain ⟨x,y,hxy,rfl⟩ := h.support z hz
  obtain ⟨u,d,hu,hd⟩ := prepare_unequal t x y hxy
  refine ⟨_,hu,?_⟩
  change Moves _ (exchangeBits _) _
  rw [exchange_triple]
  exact hd

theorem prepare_clean (t : Fin w) {ψ : Bits (Bus w) → ℂ} (h : Ready ψ)
    (i : Fin (w+1)) : ZeroAt (flagWire i) (Code.eval (prepare t) *ᵥ ψ) := by
  refine moves_zero fun z hz => ?_
  obtain ⟨x,y,hxy,rfl⟩ := h.support z hz
  obtain ⟨u,d,hu,_⟩ := prepare_unequal t x y hxy
  exact ⟨_,hu,rfl⟩

def extract (t : Fin w) : Code (Bus w) := prepare t ++ clearMinus (.inl t)

theorem extract_cost (t : Fin w) : (extract t).length ≤ 125*w^2 + 86*w + 4 := by
  rw [extract, List.length_append, clearMinus_length]
  have := prepare_cost t
  omega

theorem extract_clean (t : Fin w) {ψ : Bits (Bus w) → ℂ} (h : Ready ψ) :
    ZeroAt (.inl t) (Code.eval (extract t) *ᵥ ψ) ∧
      ∀ i : Fin (w+1), ZeroAt (flagWire i) (Code.eval (extract t) *ᵥ ψ) := by
  rw [extract, Code.eval_append, ← mulVec_mulVec]
  exact ⟨clearMinus_clean (prepare_minus t h), fun i =>
    zero_clearMinus (by simp [flagWire]) (prepare_clean t h i)⟩

end CoulombDynamics.Workspace.Borrow
