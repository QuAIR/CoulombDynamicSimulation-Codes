module

public import CoulombDynamics.Workspace.Add
public import CoulombDynamics.Workspace.Window

/-!
# Schoolbook multiplication with modular accumulation
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution

variable {I : Type} [Fintype I] [DecidableEq I] {w : ℕ}

def mask (c : I) (f : Fin w → I) : Network I (Fin w) :=
  bundle (fun j => (bit c).times (bit (f j)))

@[simp] theorem run_mask (c : I) (f : Fin w → I) (x : Bits I) :
    (mask c f).run x = if x c = 1 then x ∘ f else 0 := by
  funext i
  simp only [mask, run_bundle, run_times, run_bit]
  generalize x c = b
  fin_cases b <;> simp

theorem size_mask (c : I) (f : Fin w → I) :
    (mask c f).size ≤ w*(9+w+1) := by
  apply size_bundle
  intro i
  simp

abbrev MulState (w : ℕ) := Fin w ⊕ Fin w ⊕ Fin w

def mulStep (i : Fin w) : Network (MulState w) (MulState w) :=
  let a : Fin w → MulState w := Sum.inr ∘ Sum.inl
  let z : Fin w → MulState w := Sum.inr ∘ Sum.inr
  let shift := ((route a).fork (fixed _ 0)).thenNet (doublePlus w)
  let acc := ((route z).fork (mask (.inl i) a)).thenNet (add w)
  (route Sum.inl).fork (shift.fork acc)

theorem run_mulStep (i : Fin w) (y a z : Word w) :
    (mulStep i).run (triple y a z) =
      triple y (digits w (2 * value a))
        (digits w (value z + value a * (y i).val)) := by
  simp only [mulStep, run_fork, run_thenNet, run_route, run_mask]
  change triple y ((doublePlus w).run (Sum.elim a (fun _ => 0)))
    ((add w).run (Sum.elim z (if y i = 1 then a else 0))) = _
  rw [run_doublePlus, run_add, Fin.val_zero, add_zero]
  generalize y i = b
  fin_cases b <;> simp

def mul (w : ℕ) : Network (Pair w) (Fin w) :=
  let init : Network (Pair w) (MulState w) :=
    (route Sum.inr).fork ((route Sum.inl).fork (constant _ 0))
  (init.thenNet (loop mulStep)).thenNet (route (Sum.inr ∘ Sum.inr))

theorem value_mul (x y : Word w) :
    value ((mul w).run (Sum.elim x y)) = value x * value y % 2^w := by
  let P (k : ℕ) (s : Bits (MulState w)) := ∃ (a z : Word w),
    s = triple y a z ∧ value a = value x * 2^k % 2^w ∧
    value z = value x * low y k % 2^w
  have h₀ : P 0 (triple y x 0) := ⟨x,0,rfl,by simp [Nat.mod_eq_of_lt (value_lt x)],by simp⟩
  have hstep (i : Fin w) (s : Bits (MulState w)) (hs : P i.val s) :
      P (i.val+1) ((mulStep i).run s) := by
    obtain ⟨a,z,rfl,ha,hz⟩ := hs
    rw [run_mulStep]
    refine ⟨_,_,rfl,?_,?_⟩
    · rw [value_digits, ha, Nat.mul_mod_mod, pow_succ]
      congr 1
      ring
    · rw [value_digits, hz, ha, Nat.mod_add_mod, low_succ]
      rw [← Nat.add_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod]
      congr 1
      ring
  obtain ⟨a,z,hz,_,hv⟩ := loop_invariant mulStep _ P h₀ hstep
  change value (((loop mulStep).run (triple y x 0)) ∘ (Sum.inr ∘ Sum.inr)) = _
  rw [hz, ← low_full y]
  exact hv

theorem run_mul (x y : Word w) :
    (mul w).run (Sum.elim x y) = digits w (value x * value y) := by
  apply value_injective
  rw [value_mul, value_digits]

theorem size_mulStep (i : Fin w) : (mulStep i).size ≤ 13*w^2 + 78*w + 8 := by
  simp only [mulStep, size_fork, size_thenNet, size_route, size_fixed, size_doublePlus,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  have h := size_mask (I:=MulState w) (.inl i) (Sum.inr ∘ Sum.inl : Fin w → MulState w)
  nlinarith [size_add w]

theorem size_mul (w : ℕ) : (mul w).size ≤ 13*w^3 + 81*w^2 + 21*w := by
  have h := size_loop (w:=w) mulStep size_mulStep
  simp only [mul, size_thenNet, size_fork, size_route, size_constant,
    MulState, Fintype.card_sum, Fintype.card_fin] at h ⊢
  nlinarith

end CoulombDynamics.Workspace.Network
