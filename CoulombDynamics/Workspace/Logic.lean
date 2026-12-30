module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Bennett

/-!
# One-bit logic and a size measure for finite networks

A single size bound pays for both the forward gates and all intermediate
memory. Fan-out is realized by the explicit copies in `fork` and `route`.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution Borrow

variable {I O V : Type} [Fintype I] [DecidableEq I]
  [Fintype O] [Address O] [DecidableEq O] [Fintype V] [DecidableEq V]

def size (p : Network I O) := p.cost + p.memory

@[simp] theorem size_route (f : O → I) : (route f).size = Fintype.card O := by
  simp [size]

@[simp] theorem size_constant (b : Bits O) : (constant I b).size = Fintype.card O := by
  simp [size]

@[simp] theorem size_wiring (f : O → Source I) : (wiring f).size = Fintype.card O := by
  simp [size]

@[simp] theorem size_thenNet (p : Network I O) (q : Network O V) :
    (p.thenNet q).size = p.size + q.size + Fintype.card O := by
  simp only [size, cost_thenNet, memory_thenNet]
  omega

omit [Address O] in
@[simp] theorem size_fork (p : Network I O) (q : Network I V) :
    (p.fork q).size = p.size + q.size := by
  simp only [size, cost_fork, memory_fork]
  omega

omit [Address O] in
theorem cost_le (p : Network I O) : p.cost ≤ p.size := Nat.le_add_right _ _
omit [Address O] in
theorem memory_le (p : Network I O) : p.memory ≤ p.size := Nat.le_add_left _ _

abbrev Two := Unit ⊕ Unit

def halfXor : Network Two Unit where
  Mem := Empty
  run x _ := x (.inl ()) + x (.inr ())
  body := load (fun _ => .wire (.inl ())) ++ load (fun _ => .wire (.inr ()))
  labelled := (load_labelled _).append (load_labelled _)
  correct x := by
    refine ⟨0,?_⟩
    rw [Code.compile_append]
    have h := load_sends (fun _ : Unit => .wire (.inl ())) x 0 (0 : Bits Empty)
    have h' := load_sends (fun _ : Unit => .wire (.inr ())) x
        (fun _ => x (.inl ())) (0 : Bits Empty)
    simp only [Pi.zero_apply, zero_add, Source.read] at h h'
    exact h.append h'

def halfAnd : Network Two Unit where
  Mem := Empty
  run x _ := x (.inl ()) * x (.inr ())
  body := twoBit (.inr (.inl ())) (.inl (.inl ())) (.inl (.inr ()))
    (by simp) (by simp) (by simp) 1 1
  labelled := twoBit_labelled _ _ _ _ _ _ _ _
  correct x := by
    refine ⟨0,?_⟩
    have h := twoBit_moves (.inr (.inl ())) (.inl (.inl ())) (.inl (.inr ()))
      (by simp) (by simp) (by simp) 1 1 (triple x (0 : Bits Unit) (0 : Bits Empty))
    unfold conditionalFlip at h
    change Moves _ _ (if x (.inl ()) = 1 ∧ x (.inr ()) = 1 then
      Function.update _ _ (flipBit 0) else _) at h
    rw [update_triple] at h
    apply Eq.mp _ h
    unfold Moves
    congr 1
    generalize x (.inl ()) = a
    generalize x (.inr ()) = b
    fin_cases a <;> fin_cases b <;> rfl

@[simp] theorem size_halfXor : halfXor.size = 2 := by
  simp [size, cost, memory, halfXor]
  exact Fintype.card_eq_zero

@[simp] theorem size_halfAnd : halfAnd.size = 5 := by
  simp [size, cost, memory, halfAnd]
  exact Fintype.card_eq_zero

def bit (i : I) : Network I Unit := route (fun _ => i)
def fixed (I : Type) [Fintype I] [DecidableEq I] (b : Bit) : Network I Unit := constant I (fun _ => b)

def plus (p q : Network I Unit) := (p.fork q).thenNet halfXor
def times (p q : Network I Unit) := (p.fork q).thenNet halfAnd
def negate (p : Network I Unit) := p.plus (fixed I 1)
def chooseBit (b p q : Network I Unit) := q.plus (b.times (p.plus q))

@[simp] theorem run_bit (i : I) (x : Bits I) (j : Unit) : (bit i).run x j = x i := rfl
@[simp] theorem run_fixed (b : Bit) (x : Bits I) (j : Unit) : (fixed I b).run x j = b := rfl

@[simp] theorem run_plus (p q : Network I Unit) (x : Bits I) (j : Unit) :
    (p.plus q).run x j = p.run x () + q.run x () := rfl

@[simp] theorem run_times (p q : Network I Unit) (x : Bits I) (j : Unit) :
    (p.times q).run x j = p.run x () * q.run x () := rfl

@[simp] theorem run_negate (p : Network I Unit) (x : Bits I) (j : Unit) :
    p.negate.run x j = p.run x () + 1 := rfl

@[simp] theorem run_chooseBit (b p q : Network I Unit) (x : Bits I) (j : Unit) :
    (chooseBit b p q).run x j = if b.run x () = 1 then p.run x () else q.run x () := by
  simp only [chooseBit, run_plus, run_times]
  generalize b.run x () = c
  generalize p.run x () = u
  generalize q.run x () = v
  fin_cases c <;> fin_cases u <;> fin_cases v <;> rfl

@[simp] theorem size_bit (i : I) : (bit i).size = 1 := by simp [bit]
@[simp] theorem size_fixed (b : Bit) : (fixed I b).size = 1 := by simp [fixed]
@[simp] theorem size_plus (p q : Network I Unit) :
    (p.plus q).size = p.size + q.size + 4 := by simp [plus, add_assoc]
@[simp] theorem size_times (p q : Network I Unit) :
    (p.times q).size = p.size + q.size + 7 := by simp [times, add_assoc]
@[simp] theorem size_negate (p : Network I Unit) : p.negate.size = p.size + 5 := by
  simp [negate, add_assoc]
@[simp] theorem size_chooseBit (b p q : Network I Unit) :
    (chooseBit b p q).size = b.size + p.size + 2*q.size + 15 := by
  simp only [chooseBit, size_plus, size_times]
  omega

end CoulombDynamics.Workspace.Network
