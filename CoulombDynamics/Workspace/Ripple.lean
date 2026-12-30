module

public import CoulombDynamics.Workspace.Binary

/-!
# Ripple-carry addition with an explicit overflow wire
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution

abbrev Pair (w : ℕ) := Fin w ⊕ Fin w
abbrev State (w : ℕ) := Pair w ⊕ Fin w ⊕ Unit

variable {w : ℕ}

def sumBit (x y c : Bit) := x + y + c
def carryBit (x y c : Bit) := x * y + (x + y) * c

theorem full_adder (x y c : Bit) :
    (sumBit x y c).val + 2 * (carryBit x y c).val = x.val + y.val + c.val := by
  fin_cases x <;> fin_cases y <;> fin_cases c <;> rfl

def full (i : Fin w) : Network (State w) Two :=
  let x := bit (I:=State w) (.inl (.inl i))
  let y := bit (I:=State w) (.inl (.inr i))
  let c := bit (I:=State w) (.inr (.inr ()))
  (((x.plus y).plus c).fork ((x.times y).plus ((x.plus y).times c)))

def writeBit (i : Fin w) : State w → State w ⊕ Two
  | .inl z => .inl (.inl z)
  | .inr (.inl j) => if j = i then .inr (.inl ()) else .inl (.inr (.inl j))
  | .inr (.inr _) => .inr (.inr ())

def rippleStep (i : Fin w) := update (full i) (writeBit i)

theorem run_rippleStep (i : Fin w) (x y z : Word w) (b : Bit) :
    (rippleStep i).run (triple (Sum.elim x y) z (fun _ => b)) =
      triple (Sum.elim x y) (Function.update z i (sumBit (x i) (y i) b))
        (fun _ => carryBit (x i) (y i) b) := by
  funext t
  rcases t with j|j|j
  · rfl
  · simp only [rippleStep, run_update, Function.comp_apply, writeBit]
    by_cases h : j = i
    · subst j
      simp only [ite_true, triple, Sum.elim_inr, Sum.elim_inl, Function.update_self]
      rfl
    · simp only [h, ite_false, triple, Sum.elim_inr, Sum.elim_inl, Function.update_of_ne h]
  · rfl

def ripple (w : ℕ) (b : Bit) : Network (Pair w) (Fin w ⊕ Unit) :=
  ((route id).fork (constant (Pair w) (fun t : Fin w ⊕ Unit => Sum.elim 0 (fun _ => b) t))).thenNet
    ((loop rippleStep).thenNet (route Sum.inr))

theorem ripple_correct (x y : Word w) (c : Bit) :
    let out := (ripple w c).run (Sum.elim x y)
    value (out ∘ Sum.inl) + 2^w * (out (.inr ())).val = value x + value y + c.val := by
  let P (k : ℕ) (st : Bits (State w)) := ∃ (z : Word w) (b : Bit),
    st = triple (Sum.elim x y) z (fun _ => b) ∧
    low z k + 2^k*b.val = low x k + low y k + c.val
  have h₀ : P 0 (triple (Sum.elim x y) 0 (fun _ => c)) := ⟨0,c,rfl,by simp⟩
  have hstep (i : Fin w) (s : Bits (State w)) (hs : P i.val s) :
      P (i.val+1) ((rippleStep i).run s) := by
    obtain ⟨z,b,rfl,h⟩ := hs
    let a := sumBit (x i) (y i) b
    let d := carryBit (x i) (y i) b
    refine ⟨Function.update z i a,d,run_rippleStep _ _ _ _ _,?_⟩
    have hl : low (Function.update z i a) i.val = low z i.val := by
      apply low_congr
      intro j hj
      exact Function.update_of_ne (ne_of_lt hj : j ≠ i) _ _
    have he : a.val + 2*d.val = (x i).val + (y i).val + b.val := full_adder _ _ _
    rw [low_succ, low_succ, low_succ, hl, Function.update_self, pow_succ]
    linear_combination h + 2^i.val * he
  obtain ⟨z,b,hz,h⟩ := loop_invariant rippleStep _ P h₀ hstep
  change value (((loop rippleStep).run (triple (Sum.elim x y) 0 (fun _ => c)) ∘
      Sum.inr) ∘ Sum.inl) +
      2^w * (((loop rippleStep).run (triple (Sum.elim x y) 0 (fun _ => c)))
        (.inr (.inr ()))).val = _
  rw [hz]
  simpa only [low_full] using! h

@[simp] theorem size_rippleStep (i : Fin w) :
    (rippleStep i).size = 9*w + 43 := by
  simp [rippleStep, full, State, Pair, Two]
  omega

theorem size_ripple (w : ℕ) (c : Bit) :
    (ripple w c).size ≤ 12*w^2 + 59*w + 5 := by
  have hb := size_loop (w:=w) rippleStep (B:=9*w+43) (fun i => (size_rippleStep i).le)
  simp only [ripple, size_thenNet, size_route, size_fork, size_constant]
  simp only [State, Pair, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hb ⊢
  nlinarith

end CoulombDynamics.Workspace.Network
