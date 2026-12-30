module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Cell

/-!
# Linear-cost access without a memory oracle

The port carries one additional record, the address and a reusable
prefix register. Neither operation consumes the address.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Scan

open Execution Borrow

variable {I D : Type} [Fintype I] [Address I] [Fintype D] [Address D] {w : ℕ}

def readTable (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] : Code (Port (Buffer I D) w) :=
  lookup e (readOne D)

def swapTable (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] : Code (Port (Buffer I D) w) :=
  lookup e (swapOne D)

theorem read_length (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] :
    (readTable e D).length ≤ Fintype.card I * (10*w+2+5*Fintype.card D) :=
  lookup_length e _ (fun i => (readOne_length i).le)

theorem swap_length (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] :
    (swapTable e D).length ≤ Fintype.card I * (10*w+2+5*(3*Fintype.card D)) :=
  lookup_length e _ (fun i => (swapOne_length i).le)

variable [DecidableEq I] [DecidableEq D]

def readResult (i : I) (z : Bits (Buffer I D)) :=
  Sum.elim (z ∘ Sum.inl) ((z ∘ Sum.inr) + row (z ∘ Sum.inl) i)

def swapResult (i : I) (z : Bits (Buffer I D)) :=
  Sum.elim (write (z ∘ Sum.inl) i (z ∘ Sum.inr)) (row (z ∘ Sum.inl) i)

omit [Address I] in
theorem read_one (i : I) (z : Bits (Buffer I D)) :
    Moves (readOne D i) z (readResult i z) := by
  have h := readOne_moves i (z ∘ Sum.inl) (z ∘ Sum.inr)
  rw [elim_eta] at h
  exact h

omit [Address I] in
theorem swap_one (i : I) (z : Bits (Buffer I D)) :
    Moves (swapOne D i) z (swapResult i z) := by
  have h := swapOne_moves i (z ∘ Sum.inl) (z ∘ Sum.inr)
  rw [elim_eta] at h
  exact h

theorem read_moves (e : I ↪ Word w) (i : I) (x : Bits (Rows I D)) (y : Bits D) :
    Moves (readTable e D) (triple (Sum.elim x y) (e i) 0)
      (triple (Sum.elim x (y + row x i)) (e i) 0) :=
  lookup_moves e _ _ read_one i _

theorem swap_moves (e : I ↪ Word w) (i : I) (x : Bits (Rows I D)) (y : Bits D) :
    Moves (swapTable e D) (triple (Sum.elim x y) (e i) 0)
      (triple (Sum.elim (write x i y) (row x i)) (e i) 0) :=
  lookup_moves e _ _ swap_one i _

theorem read_illegal (e : I ↪ Word w) (b : Word w) (h : b ∉ Set.range e) (z : Bits (Buffer I D)) :
    Moves (readTable e D) (triple z b 0) (triple z b 0) :=
  lookup_miss e _ _ read_one b h _

theorem swap_illegal (e : I ↪ Word w) (b : Word w) (h : b ∉ Set.range e) (z : Bits (Buffer I D)) :
    Moves (swapTable e D) (triple z b 0) (triple z b 0) :=
  lookup_miss e _ _ swap_one b h _

end CoulombDynamics.Workspace.Scan
