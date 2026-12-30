module

public import CoulombDynamics.Leaf.Physical

/-!
# Binary wires of the path address

The public layout keeps transfer, band, commutator, endpoint and group
fields separate. Integer fields use the same little-endian convention
as the reversible arithmetic.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Frame

namespace Tape

set_option synthInstance.maxSize 2048

abbrev Transfer (m : ℕ) := FieldBits (shellCount (2*m)) ⊕ FieldBits (4096*m^3)
abbrev StageBits (m J : ℕ) := FieldBits J ⊕ Unit ⊕ Transfer m
abbrev Point (q : ℕ) := FieldBits (q+1) ⊕ Unit
abbrev Pair (q : ℕ) := Point q ⊕ Point q
abbrev Node (m J q : ℕ) := Pair q ⊕ FieldBits (q+1) ⊕ Unit ⊕ StageBits m J
abbrev High (m J q : ℕ) := FieldBits q ⊕ (Fin q × Node m J q)
abbrev Initial (m q : ℕ) := (Fin 1 × Pair q) ⊕ Transfer m
abbrev Group (w q : ℕ) (A : Type) := FieldBits (q+1) ⊕ Fin (Nat.clog 2 (w+1)*(q+1)) ⊕ A
abbrev Whole (s w q : ℕ) (A : Type) := Fin s ⊕ Group w q A

def join {A B α β : Type} (a : Bits A ≃ α) (b : Bits B ≃ β) : Bits (A ⊕ B) ≃ α × β :=
  (splitBits A B).trans (Equiv.prodCongr a b)

def rows {A α : Type} (n : ℕ) (a : Bits A ≃ α) : Bits (Fin n × A) ≃ (Fin n → α) :=
  (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => a)

def bit : Bits Unit ≃ Fin 2 := Equiv.funUnique Unit Bit
def integer (n : ℕ) : Bits (FieldBits n) ≃ Fin (binarySize n) := finFunctionFinEquiv

def transfer (m : ℕ) : Bits (Transfer m) ≃ TransferCoins m :=
  join (integer (shellCount (2*m))) (integer (4096*m^3))

def stageBits (m J : ℕ) : Bits (StageBits m J) ≃ Stage m J :=
  join (integer J) (join bit (transfer m))

def point (q : ℕ) : Bits (Point q) ≃ Position q :=
  join (integer (q+1)) (bit.trans finTwoEquiv)

def pair (q : ℕ) : Bits (Pair q) ≃ Position q × Position q :=
  join (point q) (point q)

def node (m J q : ℕ) : Bits (Node m J q) ≃ Token m J q :=
  join (pair q) (join (integer (q+1)) (join bit (stageBits m J)))

def high (m J q : ℕ) : Bits (High m J q) ≃ Paths m J q :=
  join (integer q) (rows q (node m J q))

def initial (m q : ℕ) : Bits (Initial m q) ≃ BarePaths m q :=
  join (rows 1 (pair q)) (transfer m)

def draw (w q : ℕ) : Bits (Fin (Nat.clog 2 (w+1)*(q+1))) ≃ Draw w q :=
  finFunctionFinEquiv.trans (finCongr (pow_mul _ _ _))

def group {A α : Type} (w q : ℕ) (c : Bits A ≃ α) :
    Bits (Group w q A) ≃ GroupPaths w q α :=
  join (integer (q+1)) (join (draw w q) c)

def whole {A α : Type} (s w q : ℕ) (c : Bits A ≃ α) :
    Bits (Whole s w q A) ≃ Fin (2^s) × GroupPaths w q α :=
  join finFunctionFinEquiv (group w q c)

def transferSize (m : ℕ) := Nat.clog 2 (shellCount (2*m)) + Nat.clog 2 (4096*m^3)
def nodeSize (m J q : ℕ) :=
  3*Nat.clog 2 (q+1) + 4 + Nat.clog 2 J + transferSize m
def highSize (m J q : ℕ) := Nat.clog 2 q + q * nodeSize m J q
def initialSize (m q : ℕ) := 2*Nat.clog 2 (q+1) + 2 + transferSize m
def wholeSize (s w q a : ℕ) := s + Nat.clog 2 (q+1) + Nat.clog 2 (w+1)*(q+1) + a

@[simp] theorem transfer_count (m : ℕ) : Fintype.card (Transfer m) = transferSize m := by
  simp [Transfer, transferSize, FieldBits]

@[simp] theorem node_count (m J q : ℕ) : Fintype.card (Node m J q) = nodeSize m J q := by
  simp [Node, nodeSize, StageBits, Transfer, Pair, Point, transferSize, FieldBits]
  omega

@[simp] theorem high_count (m J q : ℕ) : Fintype.card (High m J q) = highSize m J q := by
  rw [Fintype.card_sum, Fintype.card_prod, node_count, Fintype.card_fin, Fintype.card_fin]
  rfl

@[simp] theorem initial_count (m q : ℕ) : Fintype.card (Initial m q) = initialSize m q := by
  simp [Initial, initialSize, Pair, Point, Transfer, transferSize, FieldBits]
  omega

@[simp] theorem whole_count (s w q : ℕ) (A : Type) [Fintype A] :
    Fintype.card (Whole s w q A) = wholeSize s w q (Fintype.card A) := by
  simp [Whole, Group, FieldBits, wholeSize, add_assoc]

end Tape
end CoulombDynamics.Leaf
