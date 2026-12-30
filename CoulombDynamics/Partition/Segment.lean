module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Prefix
public import CoulombDynamics.Workspace.Multiplex

/-!
# Segmented reversible prefix operations

Each row carries a reset bit. An associative network on values lifts
to an associative network on marked rows, so the ordinary parallel
prefix circuit distributes interval headers and accumulates ranks.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Segment

open Workspace Workspace.Network Workspace.Routing Workspace.Borrow Execution

abbrev Marked (A : Type) := Unit ⊕ A

variable {A : Type}

def mark (x : Bits (Marked A)) := x (.inl ())
def field (x : Bits (Marked A)) : Bits A := x ∘ Sum.inr
def item (b : Bit) (y : Bits A) : Bits (Marked A) := Sum.elim (fun _ => b) y

@[simp] theorem mark_item (b : Bit) (y : Bits A) : mark (item b y) = b := rfl
@[simp] theorem field_item (b : Bit) (y : Bits A) : field (item b y) = y := rfl

theorem item_eq (x : Bits (Marked A)) : item (mark x) (field x) = x := by
  funext i
  rcases i with ⟨⟩ | i <;> rfl

def combine (f : Bits A → Bits A → Bits A) (x y : Bits (Marked A)) :=
  if mark y = 1 then y else item (mark x) (f (field x) (field y))

theorem associative {f : Bits A → Bits A → Bits A}
    (h : ∀ a b c, f (f a b) c = f a (f b c)) (x y z : Bits (Marked A)) :
    combine f (combine f x y) z = combine f x (combine f y z) := by
  by_cases hz : mark z = 1
  · simp [combine,hz]
  by_cases hy : mark y = 1 <;> simp [combine,hz,hy,h]

variable [Fintype A] [Address A] [DecidableEq A]
  (p : Network (A ⊕ A) A)

def pull : Network (Marked A ⊕ Marked A) (A ⊕ A) :=
  (Network.route (Sum.inl ∘ Sum.inr)).fork (Network.route (Sum.inr ∘ Sum.inr))

def operation : Network (Marked A ⊕ Marked A) (Marked A) :=
  mux (bit (.inr (.inl ()))) (Network.route Sum.inr)
    ((bit (.inl (.inl ()))).fork (pull.thenNet p))

theorem joint_operation : joint (operation p) = combine (joint p) := by
  funext x y
  rw [operation, joint, run_mux]
  rfl

theorem size_operation : (operation p).size ≤
    p.size + (Fintype.card A)^2 + 35 * Fintype.card A + 33 := by
  unfold operation
  refine (size_mux _ _ _).trans ?_
  simp only [pull, size_fork, size_thenNet, size_route, size_bit, Marked,
    Fintype.card_sum, Fintype.card_unit]
  nlinarith

theorem operation_assoc (h : ∀ a b c, joint p (joint p a b) c = joint p a (joint p b c)) :
    ∀ x y z, joint (operation p) (joint (operation p) x y) z =
      joint (operation p) x (joint (operation p) y z) := by
  rw [joint_operation]
  exact associative h

theorem segmented_moves {n k : ℕ} [NeZero n]
    (h : ∀ a b c, joint p (joint p a b) c = joint p a (joint p b c))
    (hn : n ≤ 2^k) (x : Fin n → Bits (Marked A)) (y : Bits (Block n (Marked A))) :
    Moves (prefixCircuit (operation p) n k) (triple (Function.uncurry x) y 0)
      (triple (Function.uncurry x)
        (y + Function.uncurry (inclusive (combine (joint p)) x)) 0) := by
  rw [← joint_operation]
  exact prefix_moves _ (operation_assoc p h) hn x y

def copy (A : Type) [Fintype A] [Address A] [DecidableEq A] : Network (A ⊕ A) A :=
  Network.route Sum.inl

theorem copy_assoc (x y z : Bits A) :
    joint (copy A) (joint (copy A) x y) z = joint (copy A) x (joint (copy A) y z) := rfl

@[simp] theorem copy_joint (x y : Bits A) : joint (copy A) x y = x := rfl

variable {w : ℕ}

theorem add_assoc (x y z : Word w) :
    joint (add w) (joint (add w) x y) z = joint (add w) x (joint (add w) y z) := by
  apply value_injective
  simp only [joint, value_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

end CoulombDynamics.Partition.Segment
