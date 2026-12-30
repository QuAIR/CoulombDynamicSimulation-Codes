module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.FastOutput
public import CoulombDynamics.Workspace.Borrow.PrintBits

/-!
# Prefix scans as networks with linear work and logarithmic depth
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow
set_option synthInstance.maxSize 2048

variable {A D : Type} [Fintype A] [Address A] [DecidableEq A] (p : Network (A ⊕ A) A)

theorem jointCode_printable (t : Prop) [Decidable t] : Code.Printable 1 (jointCode p t) := by
  rw [jointCode]
  split
  · exact p.xorOut_printable
  exact (copyRows_printable A).onWires _

theorem level_printable (n r : ℕ) [NeZero n] : Code.Printable 1 (level p n r) :=
  (((copyRows_printable _).onWires (copyAt p n)).append
    (across_printable (combineAt p r) _ (fun i => jointCode_printable p (r ≤ i.val)))).append
    ((swapRows_printable _).onWires (nextAt p n))

theorem levels_printable (n : ℕ) [NeZero n] (l : List ℕ) : Code.Printable 1 (levels p n l) := by
  induction l with
  | nil => exact Code.Printable.nil
  | cons r l ih =>
    rw [levels]
    exact ((level_printable p n r).onWires _).append (ih.onWires _)

omit [Fintype A] [DecidableEq A] [Address A] in
theorem xorPass_printable [Fintype D] [Address D] {q : Code (D ⊕ A)} (h : Code.Printable 1 q) :
    Code.Printable 1 (xorPass q) :=
  ((h.onWires live).append ((copyRows_printable D).onWires save)).append (h.onWires live).inverse

theorem prefixCircuit_printable (n k : ℕ) [NeZero n] : Code.Printable 1 (prefixCircuit p n k) :=
  xorPass_printable (levels_printable p n (steps k))

def jointCode_labelled (t : Prop) [Decidable t] : Code.Labelled 1 (jointCode p t) := by
  rw [jointCode]
  split
  · exact p.xorOut_labelled
  exact (copyRows_labelled A).onWires _

def level_labelled (n r : ℕ) [NeZero n] : Code.Labelled 1 (level p n r) :=
  (((copyRows_labelled _).onWires (copyAt p n)).append
    (across_labelled (combineAt p r) _ (fun i => jointCode_labelled p (r ≤ i.val)))).append
    ((swapRows_labelled _).onWires (nextAt p n))

def levels_labelled (n : ℕ) [NeZero n] (l : List ℕ) : Code.Labelled 1 (levels p n l) := by
  induction l with
  | nil => exact Code.Labelled.nil
  | cons r l ih =>
    rw [levels]
    exact ((level_labelled p n r).onWires _).append (ih.onWires _)

def xorPass_labelled [Fintype D] [Address D] {q : Code (D ⊕ A)} (h : Code.Labelled 1 q) :
    Code.Labelled 1 (xorPass q) :=
  ((h.onWires live).append ((copyRows_labelled D).onWires save)).append (h.onWires live).inverse

def prefixCircuit_labelled (n k : ℕ) [NeZero n] : Code.Labelled 1 (prefixCircuit p n k) :=
  xorPass_labelled (levels_labelled p n (steps k))

end CoulombDynamics.Workspace.Routing

namespace CoulombDynamics.Partition.Parallel

open Workspace Workspace.Routing Workspace.Borrow Execution
set_option synthInstance.maxSize 2048

variable {A : Type} [Fintype A] [Address A] [DecidableEq A] {n k w : ℕ}

def Associative (p : Network (A ⊕ A) A) : Prop :=
  ∀ a b c, joint p (joint p a b) c = joint p a (joint p b c)

variable (p : Network (A ⊕ A) A) (ha : Associative p)

def scan (p : Network (A ⊕ A) A) (ha : Associative p) [NeZero n] (hn : n ≤ 2^k) :
    Network (Block n A) (Block n A) where
  Mem := Fin (steps k).length × LevelBank p n
  run x := Function.uncurry (inclusive (joint p) (Function.curry x))
  body := prefixCircuit p n k
  labelled := prefixCircuit_labelled p n k
  correct x := by
    refine ⟨0, ?_⟩
    have h := prefix_moves p ha hn (Function.curry x) 0
    rw [zero_add] at h
    exact h

variable [NeZero n]

theorem scan_run (hn : n ≤ 2^k) (x : Fin n → Bits A) :
    (scan p ha hn).run (Function.uncurry x) = Function.uncurry (inclusive (joint p) x) := rfl

def scanCost (k a b : ℕ) := 2 * (k * (2*a + 5*b + 4)) + b + k * (3*b+a) + 1

theorem scan_rate (hn : n ≤ 2^k) :
    Rate (scan p ha hn) n (scanCost k p.size (Fintype.card A)) := by
  constructor
  · have hg := prefix_length p n k
    have hw : (scan p ha hn).memory = k * (n * (3 * Fintype.card A + p.memory)) := by
      change Fintype.card (Fin (steps k).length × LevelBank p n) = _
      simp only [LevelBank, LocalAux, Block, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
        steps_length, Network.memory]
      ring
    rw [Network.size, hw]
    refine (Nat.add_le_add_right hg _).trans ?_
    rw [scanCost]
    have hc := p.cost_le
    have hi := p.memory_le
    calc
      _ ≤ 2*(k*(n*(2*p.size + 5*Fintype.card A + 4))) + n*Fintype.card A +
          k*(n*(3*Fintype.card A + p.size)) := by
        refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))) _) ?_
        · omega
        · gcongr
      _ ≤ _ := by nlinarith
  · refine (prefix_depth p n k).weaken ?_
    rw [scanCost]
    have := p.cost_le
    gcongr
    nlinarith

def segmented (hn : n ≤ 2^k) :=
  scan (Segment.operation p) (Segment.operation_assoc p ha) hn

theorem segmented_rate (hn : n ≤ 2^k) :
    Rate (segmented p ha hn) n (scanCost k
      (p.size + Fintype.card A ^ 2 + 35 * Fintype.card A + 33) (1 + Fintype.card A)) := by
  refine (scan_rate _ (Segment.operation_assoc p ha) hn).lift ?_
  simp only [Segment.Marked, Fintype.card_sum, Fintype.card_unit]
  have h := Segment.size_operation p
  unfold scanCost
  gcongr

end CoulombDynamics.Partition.Parallel
