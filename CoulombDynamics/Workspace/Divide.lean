module

public import CoulombDynamics.Workspace.DivideStep

/-!
# Restoring division at every nonzero denominator
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution

variable {w : ℕ}

def high (x : Word w) (k : ℕ) := value x / 2^(w-k)

@[simp] theorem high_zero (x : Word w) : high x 0 = 0 := by
  simp [high, Nat.div_eq_of_lt (value_lt x)]

@[simp] theorem high_full (x : Word w) : high x w = value x := by simp [high]

theorem high_lt (x : Word w) (k : ℕ) : high x k < 2^w :=
  (Nat.div_le_self _ _).trans_lt (value_lt x)

theorem high_succ (x : Word w) (i : Fin w) :
    high x (i.val+1) = 2 * high x i.val + (x i.rev).val := by
  have he : w-i.val = i.rev.val + 1 := by rw [Fin.val_rev]; omega
  have hf : w-(i.val+1) = i.rev.val := by rw [Fin.val_rev]
  unfold high
  rw [he, hf, digit_value, pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]

def divMod (w : ℕ) : Network (Pair w) (Pair w) :=
  let init := (route (id : Pair w → Pair w)).fork (constant _ (0 : Bits (Pair w)))
  (init.thenNet (loop divideStep)).thenNet (route Sum.inr)

theorem divMod_correct (x y : Word w) (hy : 0 < value y) :
    let out := (divMod w).run (Sum.elim x y)
    value (out ∘ Sum.inl) = value x / value y ∧ value (out ∘ Sum.inr) = value x % value y := by
  let P (k : ℕ) (s : Bits (DivState w)) := ∃ (q r : Word w),
    s = divState x y q r ∧ high x k = value y * value q + value r ∧ value r < value y
  have h₀ : P 0 (divState x y 0 0) := ⟨0,0,rfl,by simp,by simpa⟩
  have hstep (i : Fin w) (s : Bits (DivState w)) (hs : P i.val s) :
      P (i.val+1) ((divideStep i).run s) := by
    obtain ⟨q,r,rfl,h,hr⟩ := hs
    let t := 2*value r + (x i.rev).val
    have ht : high x (i.val+1) = value y * (2*value q) + t := by
      rw [high_succ, h]
      unfold t
      ring
    have hl := high_lt x (i.val+1)
    have hq : t < 2*value y := by
      unfold t
      have := (x i.rev).isLt
      omega
    have hv : value (digits w t) = t := by
      rw [value_digits, Nat.mod_eq_of_lt (by omega : t < 2^w)]
    rw [run_divideStep]
    change P _ (if value y ≤ value (digits w t) then _ else _)
    split
    · rename_i he
      have ha : 2*value q + 1 < 2^w := by nlinarith
      refine ⟨_,_,rfl,?_,?_⟩
      · rw [value_sub_of_le _ _ he, hv, value_digits, Nat.mod_eq_of_lt ha, mul_add, mul_one]
        omega
      · rw [value_sub_of_le _ _ he, hv]
        omega
    · rename_i he
      have ha : 2*value q < 2^w := by nlinarith
      refine ⟨_,_,rfl,?_,?_⟩
      · rw [value_digits, Nat.mod_eq_of_lt ha, hv, ht]
      · exact lt_of_not_ge he
  obtain ⟨q,r,hs,h,hr⟩ := loop_invariant divideStep _ P h₀ hstep
  rw [high_full] at h
  have hc : (divMod w).run (Sum.elim x y) = Sum.elim q r := by
    have ha : (0 : Bits (Pair w)) = Sum.elim (0 : Word w) (0 : Word w) := by
      funext j
      cases j <;> rfl
    simp only [divMod, run_thenNet, run_fork, run_constant, run_route, Function.comp_id, ha]
    exact congrArg (fun st : Bits (DivState w) => st ∘ Sum.inr) hs
  rw [hc]
  change value q = value x / value y ∧ value r = value x % value y
  rw [h, Nat.mul_add_div hy, Nat.div_eq_of_lt hr, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr]
  exact ⟨rfl,rfl⟩

def div (w : ℕ) := (divMod w).thenNet (route Sum.inl)
def rem (w : ℕ) := (divMod w).thenNet (route Sum.inr)

theorem value_div (x y : Word w) (hy : 0 < value y) :
    value ((div w).run (Sum.elim x y)) = value x / value y := (divMod_correct x y hy).1

theorem value_rem (x y : Word w) (hy : 0 < value y) :
    value ((rem w).run (Sum.elim x y)) = value x % value y := (divMod_correct x y hy).2

theorem size_divMod (w : ℕ) :
    (divMod w).size ≤ 14*w^3 + 134*w^2 + 33*w := by
  have h := size_loop (w:=w) divideStep size_divideStep
  simp only [divMod, size_thenNet, size_fork, size_route, size_constant,
    DivState, Pair, Fintype.card_sum, Fintype.card_fin] at h ⊢
  nlinarith

theorem size_div (w : ℕ) : (div w).size ≤ 14*w^3 + 134*w^2 + 36*w := by
  simp [div]
  have := size_divMod w
  omega

theorem size_rem (w : ℕ) : (rem w).size ≤ 14*w^3 + 134*w^2 + 36*w := by
  simp [rem]
  have := size_divMod w
  omega

end CoulombDynamics.Workspace.Network
