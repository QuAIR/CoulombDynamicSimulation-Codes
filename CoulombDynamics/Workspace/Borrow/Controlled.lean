module

public import CoulombDynamics.Workspace.Borrow.Toggle

/-!
# Basis action of a controlled subroutine and wire exchange
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix

variable {W : Type} [Fintype W] [DecidableEq W]

theorem control_active (p : Code W) {x y : Bits (W ⊕ Unit)} {s : Bit}
    (hx : x (.inr ()) = s) (hy : y (.inr ()) = s)
    (hp : Moves p (x ∘ Sum.inl) (y ∘ Sum.inl)) :
    Moves (Code.control s p) x y := by
  change Code.eval _ *ᵥ ket x = _
  rw [Code.eval_control]
  funext z
  rw [mulVec_ket]
  by_cases hz : z (.inr ()) = s
  · rw [controlled_active _ _ _ _ hz, place_left, tensor_apply, Matrix.one_apply]
    have he : z ∘ Sum.inr = x ∘ Sum.inr := funext (fun ⟨⟩ => hz.trans hx.symm)
    have hzy : z ∘ Sum.inl = y ∘ Sum.inl ↔ z = y := by
      refine ⟨fun h => ?_,by rintro rfl; rfl⟩
      funext i
      cases i with
      | inl j => exact congrFun h j
      | inr j => exact hz.trans hy.symm
    rw [ite_eq_left he, mul_one, ← mulVec_ket (Code.eval p) (x ∘ Sum.inl) (z ∘ Sum.inl), hp.eval]
    simp only [ket_apply, hzy]
  have hzx : z ≠ x := fun e => hz ((congrFun e _).trans hx)
  have hzy : z ≠ y := fun e => hz ((congrFun e _).trans hy)
  rw [controlled_idle _ _ _ _ hz, Matrix.one_apply, ket_apply, ite_eq_right hzx, ite_eq_right hzy]

theorem control_inactive (p : Code W) {x : Bits (W ⊕ Unit)} {s : Bit}
    (hx : x (.inr ()) ≠ s) : Moves (Code.control s p) x x := by
  change Code.eval _ *ᵥ ket x = _
  rw [Code.eval_control]
  funext z
  rw [mulVec_ket, ket_apply]
  by_cases hz : z (.inr ()) = s
  · have hr : z ∘ Sum.inr ≠ x ∘ Sum.inr := fun e => hx ((congrFun e ()).symm.trans hz)
    have hzx : z ≠ x := fun e => hx ((congrFun e _).symm.trans hz)
    rw [controlled_active _ _ _ _ hz, place_left, tensor_apply, Matrix.one_apply,
      ite_eq_right hr, mul_zero, ite_eq_right hzx]
  rw [controlled_idle _ _ _ _ hz, Matrix.one_apply]

omit [Fintype W] in
def swapBits (a b : W) : Code W :=
  if h : a = b then [] else xorBit a b h ++ xorBit b a (Ne.symm h) ++ xorBit a b h

omit [Fintype W] in
theorem swapBits_length (a b : W) : (swapBits a b).length ≤ 3 := by
  unfold swapBits
  split <;> simp

theorem swapBits_moves (a b : W) (x : Bits W) :
    Moves (swapBits a b) x (x ∘ Equiv.swap a b) := by
  unfold swapBits
  split
  · subst b
    simp
  rename_i h
  have H := ((xorBit_moves a b h x).append (xorBit_moves b a (Ne.symm h) _)).append
    (xorBit_moves a b h _)
  convert H using 1
  funext i
  by_cases hi : i = a
  · subst i
    simp only [Function.comp_apply, Equiv.swap_apply_left, Function.update_self,
      Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
    generalize x a = s
    generalize x b = t
    fin_cases s <;> fin_cases t <;> rfl
  by_cases hj : i = b
  · subst i
    simp only [Function.comp_apply, Equiv.swap_apply_right, Function.update_self,
      Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
    generalize x a = s
    generalize x b = t
    fin_cases s <;> fin_cases t <;> rfl
  simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]

end CoulombDynamics.Workspace.Borrow
