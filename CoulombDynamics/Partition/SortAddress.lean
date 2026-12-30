module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.ExchangeLayout
public import CoulombDynamics.Workspace.Routing.Wiring

/-!
# Addressing the comparator histories without creating a layer list

The sorting network is a specification of the physical wires. A
position on its history tape is numbered using the triangular count,
in both directions. The arithmetic address is equal to the entire
original instance, including the relative offsets in sums and the
row strides in products.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition

open Execution Workspace Workspace.Routing

namespace SortAddress

@[instance_reducible]
def tape {n m : ℕ} (h : n = m) : Address (Fin n) :=
  ⟨m,finCongr h⟩

theorem tape_eq {n m : ℕ} (h : n = m) :
    tape h = (inferInstance : Address (Fin n)) := by
  subst m
  rfl

@[instance_reducible]
def arithmetic (k w : ℕ) (I : Type) [Address I] : Address (SortWires k w I) :=
  letI : Address (Fin (sort k true).length) := tape (sort_count k true)
  inferInstanceAs (Address (Data k w I ⊕ Fin (sort k true).length × Routing.Bank k w))

theorem arithmetic_eq (k w : ℕ) (I : Type) [Address I] :
    arithmetic k w I = (inferInstance : Address (SortWires k w I)) := by
  unfold arithmetic
  rw [tape_eq]
  rfl

def count (k w d : ℕ) :=
  2^(k+1)*(w+d) + layerCount k * (2^k * Address.extent (Routing.Aux w))

theorem count_eq (k w : ℕ) (I : Type) [Address I] :
    (arithmetic k w I).extent = count k w (Address.extent I) := rfl

end SortAddress

namespace Exchange

@[instance_reducible]
def arithmetic (k w : ℕ) (I : Type) [Address I] : Address (Wires k w I) :=
  letI : Address (Bank k w I) := SortAddress.arithmetic k (wide k w) I
  inferInstanceAs (Address (Data k (w+1) I ⊕ Bank k w I ⊕ Bank k w I))

theorem arithmetic_eq (k w : ℕ) (I : Type) [Address I] :
    arithmetic k w I = (inferInstance : Address (Wires k w I)) := by
  unfold arithmetic
  rw [SortAddress.arithmetic_eq]
  rfl

def count (k w d : ℕ) :=
  let b := SortAddress.count k (wide k w) d
  2^(k+1)*(w+1+d) + (b+b)

theorem count_eq (k w : ℕ) (I : Type) [Address I] :
    (arithmetic k w I).extent = count k w (Address.extent I) := rfl

end Exchange
end CoulombDynamics.Partition
