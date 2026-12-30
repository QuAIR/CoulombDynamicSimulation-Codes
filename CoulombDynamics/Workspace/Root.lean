module

public import CoulombDynamics.Workspace.RootStep

/-!
# Integer square root by bisection from the most significant bit
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution

variable {w : ℕ}

def sqrt (w : ℕ) : Network (Fin w) (Fin w) :=
  (((route id).fork (constant _ 0)).thenNet (loop rootStep)).thenNet (route Sum.inr)

theorem value_sqrt (x : Word w) : value ((sqrt w).run x) = Nat.sqrt (value x) := by
  let a := Nat.sqrt (value x)
  let P (k : ℕ) (s : Bits (Pair w)) := ∃ r : Word w, s = Sum.elim x r ∧
    value r ≤ a ∧ a < value r + 2^(w-k) ∧ value r + 2^(w-k) ≤ 2^w
  have ha : a < 2^w := (Nat.sqrt_le_self _).trans_lt (value_lt x)
  have h₀ : P 0 (Sum.elim x 0) := ⟨0,rfl,by simp,by simpa,by simp⟩
  have hstep (i : Fin w) (s : Bits (Pair w)) (hs : P i.val s) :
      P (i.val+1) ((rootStep i).run s) := by
    obtain ⟨r,rfl,hr,hl,ht⟩ := hs
    have he : w-i.val = i.rev.val + 1 := by rw [Fin.val_rev]; omega
    have hf : w-(i.val+1) = i.rev.val := by rw [Fin.val_rev]
    rw [he, pow_succ] at hl ht
    have hb : 0 < (2:ℕ)^i.rev.val := by positivity
    have hc : value (digits w (value r + 2^i.rev.val)) = value r + 2^i.rev.val := by
      rw [value_digits, Nat.mod_eq_of_lt (by omega : value r + 2^i.rev.val < 2^w)]
    rw [run_rootStep]
    rw [hc]
    change P (i.val+1) (Sum.elim _ (if value r + 2^i.rev.val ≤ a then _ else _))
    split
    · refine ⟨_,rfl,?_⟩
      rw [hc,hf]
      omega
    · refine ⟨_,rfl,?_⟩
      rw [hf]
      omega
  obtain ⟨r,hr,hl,hu,_⟩ := loop_invariant rootStep _ P h₀ hstep
  change value ((loop rootStep).run (Sum.elim x 0) ∘ Sum.inr) = a
  rw [hr]
  change value r = a
  rw [Nat.sub_self, pow_zero] at hu
  omega

theorem run_sqrt (x : Word w) : (sqrt w).run x = digits w (Nat.sqrt (value x)) := by
  apply value_injective
  rw [value_sqrt, value_digits, Nat.mod_eq_of_lt
    ((Nat.sqrt_le_self _).trans_lt (value_lt x))]

theorem size_sqrt (w : ℕ) :
    (sqrt w).size ≤ 104*w^4 + 389*w^3 + 312*w^2 + 23*w := by
  have h := size_loop (w:=w) rootStep size_rootStep
  simp only [sqrt, size_thenNet, size_fork, size_route, size_constant,
    Pair, Fintype.card_sum, Fintype.card_fin] at h ⊢
  nlinarith

end CoulombDynamics.Workspace.Network
