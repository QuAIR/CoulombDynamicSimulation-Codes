module

public import CoulombDynamics.Leaf.WalkBracket
public import CoulombDynamics.Leaf.WalkSelect

/-!
# Fixed and mutable parts of a path address

Assignments, directions and band labels are immutable. Each stage
borrows just one transfer slot from the reel. Nested subpaths observe
disjoint contiguous intervals.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


def fetch {β : Type*} (f : ℕ → β) (a k : ℕ) : Fin k → β := fun i => f (a+i.val)

namespace fetch
variable {β : Type*} (f : ℕ → β) (a j k : ℕ)

@[simp] theorem head : fetch f a (k+1) 0 = f a := by simp [fetch]

theorem cons : Fin.cons (f a) (fetch f (a+1) k) = fetch f a (k+1) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp [fetch,show a+1+i.val = a+(i.val+1) by omega]

theorem append : Fin.appendEquiv j k (fetch f a j,fetch f (a+j) k) =
    fetch f a (j+k) := by
  funext i
  cases i using Fin.addCases <;> simp [fetch,add_assoc]

theorem split : (Fin.appendEquiv j k).symm (fetch f a (j+k)) =
    (fetch f a j,fetch f (a+j) k) := by rw [← append,Equiv.symm_apply_apply]

end fetch

structure Pattern (α : Type*) (J q : ℕ) where
  pair : ℕ → α × α
  band : ℕ → Band J
  dir : ℕ → Fin 2
  tag : ℕ → Fin 2
  ctrl : ℕ → Choice q

namespace Pattern

variable {α σ V : Type*} {n m g s J q k j : ℕ} {pack : Label n σ → V} {t : Finset V}
  (P : Pattern α J q) (L : Lookup α pack t)

def address (r : Reel m) (i : ℕ) : Stage m J := (P.band i,P.dir i,r i)
def tagged (r : Reel m) (i : ℕ) := (P.tag i,P.address r i)
def chain (a k : ℕ) (r : Reel m) : ChainCoins m J k := fetch (P.address r) a k
def openCoins (a b k : ℕ) (r : Reel m) : OpenCoins m J k := (r a,P.chain b k r)
def labels (a k : ℕ) (r : Reel m) : Tagged m J k := fetch (P.tagged r) a k
def coins (i d a k : ℕ) (r : Reel m) : Syntax m J q d k :=
  (fetch P.ctrl i d,P.labels a k r)
def edges (a k : ℕ) := fetch (L.edge ∘ P.pair) a k
def Ready (a k : ℕ) := ∀ i, a ≤ i → i < a+k → L.available (P.pair i)

theorem edges_eq (a k : ℕ) : P.edges L a k = L.unfoldWord (fetch P.pair a k) := rfl

theorem ready_of_valid [DecidableEq σ] [DecidableEq V] {a k : ℕ}
    (h : L.validWord (fetch P.pair a k)) : P.Ready L a k := by
  intro i hi hk
  let j : Fin k := ⟨i-a,by omega⟩
  have e : fetch P.pair a k j = P.pair i := congrArg P.pair (Nat.add_sub_of_le hi)
  rw [← e]
  exact ⟨⟨(h.1 j).1,Lookup.left_mem h.2 j⟩,⟨(h.1 j).2,Lookup.right_mem h.2 j⟩⟩

def exposed (a b k : ℕ) : Set ℕ := {a} ∪ Set.Ico b (b+k)

theorem reads_open (a b k : ℕ) : Walk.Reads (P.openCoins (m:=m) a b k) (exposed a b k) := by
  intro r u h
  refine Prod.ext (h a (.inl rfl)) ?_
  funext i
  exact congrArg (fun v => (P.band _,P.dir _,v)) (h (b+i.val) (.inr ⟨by omega,by omega⟩))

theorem reads_chain (a k : ℕ) : Walk.Reads (P.chain (m:=m) a k) (Set.Ico a (a+k)) := by
  intro r u h
  funext i
  exact congrArg (fun v => (P.band _,P.dir _,v)) (h (a+i.val) ⟨by omega,by omega⟩)

theorem reads_labels (a k : ℕ) : Walk.Reads (P.labels (m:=m) a k) (Set.Ico a (a+k)) := by
  intro r u h
  funext i
  exact congrArg (fun v => (P.tag _,P.band _,P.dir _,v)) (h (a+i.val) ⟨by omega,by omega⟩)

theorem push (a b k : ℕ) (r : Reel m) :
    pushStage m J k (P.band b,P.dir b,P.openCoins a (b+1) k r,r b) =
      P.openCoins a b (k+1) r := Prod.ext rfl (fetch.cons (P.address r) b k)

theorem close (a k : ℕ) (r : Reel m) :
    closeStage m J k (P.dir a,P.band a,P.openCoins a (a+1) k r) =
      P.chain a (k+1) r := fetch.cons (P.address r) a k

end Pattern
end CoulombDynamics.Leaf
