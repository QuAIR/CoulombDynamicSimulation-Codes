module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Parallel

/-!
# Parallel output and permutation of registers

A depth-preserving version of compute, copy and uncompute. The last
pass of copies is a layer on disjoint pairs of wires.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Parallel

open Workspace Workspace.Routing Workspace.Borrow Execution Function.Embedding
set_option synthInstance.maxSize 2048

variable {I O U : Type} {n a b : ℕ}

def taps : (O ⊕ O) ↪ (I ⊕ O ⊕ O ⊕ U) where
  toFun
    | .inl i => .inr (.inr (.inl i))
    | .inr i => .inr (.inl i)
  inj' := by rintro (x|x) (y|y) h <;> simp_all

variable [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]

abbrev Work (p : Network I O) := O ⊕ p.Mem

def clean (p : Network I O) : Code (I ⊕ O ⊕ Work p) :=
  Code.onWires Network.stage p.body ++ Code.onWires taps (copyRows O) ++
    Code.inverse (Code.onWires Network.stage p.body)

theorem clean_printable (p : Network I O) : Code.Printable 1 (clean p) :=
  ((p.printable.onWires Network.stage).append ((copyRows_printable O).onWires taps)).append
    (p.printable.onWires Network.stage).inverse

theorem clean_moves (p : Network I O) (x : Bits I) (y : Bits O) :
    Moves (clean p) (triple x y 0) (triple x (y + p.run x) 0) := by
  obtain ⟨g,hg⟩ := p.correct x
  let middle (z : Bits O) : Bits (I ⊕ O ⊕ Work p) := triple x z (Sum.elim (p.run x) g)
  have pass (z : Bits O) :
      Moves (Code.onWires Network.stage p.body) (triple x z 0) (middle z) := by
    apply Moves.onWires
    · unfold Moves
      convert hg using 1 <;> funext i <;> rcases i with i|j|u <;> rfl
    rw [rest_eq_iff]
    rintro (i|j|a|b) h
    · rfl
    · rfl
    · exact False.elim (h ⟨.inr (.inl a),rfl⟩)
    · exact False.elim (h ⟨.inr (.inr b),rfl⟩)
  refine ((pass y).append ?_).append (pass _).inverse
  apply Moves.onWires
  · convert copyRows_moves (p.run x) y using 1 <;> funext j <;> cases j <;> rfl
  rw [rest_eq_iff]
  rintro (i|j|u) h
  · rfl
  · exact False.elim (h ⟨.inr j,rfl⟩)
  · rfl

theorem clean_zero (p : Network I O) (x : Bits I) :
    Moves (clean p) (triple x 0 0) (triple x (p.run x) 0) := by
  simpa only [zero_add] using clean_moves p x 0

theorem clean_length (p : Network I O) :
    (clean p).length = 2 * p.cost + Fintype.card O := by
  simp only [clean, List.length_append, Code.length_onWires, Code.length_inverse, copyRows_length,
    Network.cost]
  omega

theorem clean_bounds {p : Network I O} (h : Rate p n a) (hb : Fintype.card O ≤ n * b) :
    (clean p).length ≤ n * (2*a + b) ∧
    Fintype.card (Work p) ≤ n * (a+b) ∧
    RunsIn (Code.compile (clean p)) (2*a+1) := by
  have h₁ : RunsIn (Code.compile
      (Code.onWires (Network.stage (I := I) (O := O) (A := p.Mem)) p.body)) a := by
    rw [Code.compile_onWires]
    exact h.depth.map _
  refine ⟨?_,?_,?_⟩
  · rw [clean_length, Nat.mul_add, Nat.mul_left_comm n 2]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (p.cost_le.trans h.size)) hb
  · rw [Network.scratch_card, Nat.mul_add, Nat.add_comm]
    exact Nat.add_le_add (p.memory_le.trans h.size) hb
  · rw [clean, Code.compile_append, Code.compile_append, Code.compile_onWires, Code.compile_onWires]
    exact (((h.depth.map _).serial ((copyRows_depth _).map _)).serial
      (reverse_depth h₁)).weaken (by omega)

def permute (e : O ↪ I) : Network I O where
  Mem := Empty
  run x := x ∘ e
  body := Code.onWires (sumMap e inl) (copyRows O)
  labelled := (copyRows_labelled O).onWires _
  correct x := by
    refine ⟨0, ?_⟩
    apply Moves.onWires
    · convert copyRows_zero (x ∘ e) using 1 <;> funext j <;> cases j <;> rfl
    rw [rest_eq_iff]
    rintro (i|j|u) h
    · rfl
    · exact False.elim (h ⟨.inr j,rfl⟩)
    · exact u.elim

@[simp] theorem permute_run (e : O ↪ I) (x : Bits I) : (permute e).run x = x ∘ e := rfl

theorem permute_rate (e : O ↪ I) (hc : Fintype.card O ≤ n*a) (ha : 1 ≤ a) :
    Rate (permute e) n a := by
  constructor
  · simp [Network.size, Network.cost, Network.memory, permute, copyRows_length]
    change Fintype.card O + Fintype.card Empty ≤ n * a
    rw [show Fintype.card Empty = 0 from Fintype.card_eq_zero, Nat.add_zero]
    exact hc
  · simp only [permute, Code.compile_onWires]
    exact ((copyRows_depth _).map _).weaken ha

end CoulombDynamics.Partition.Parallel
