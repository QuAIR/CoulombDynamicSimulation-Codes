module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Build

/-!
# Batching register updates

A transition reads the old state and writes all new fields at once.
The auxiliary registers created by the arithmetic are part of the
network size bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Workspace.Network

namespace Expr

abbrev Bank (J : Type) (w : ℕ) := J × Arithmetic.Z w

variable {I J D : Type} [Fintype D] [DecidableEq D] [Fintype J] [Address J] [DecidableEq J]
  {w t k size : ℕ}

def assemble (v : J → Network D Unit) : Network D J :=
  let e := Address.number J
  (bundle fun j => v (e.symm j)).thenNet (route e)

@[simp] theorem assemble_run (v : J → Network D Unit) (x : Bits D) (j : J) :
    (assemble v).run x j = (v j).run x () := by
  simp [assemble]

theorem assemble_size (v : J → Network D Unit) (ht : ∀ j, (v j).size ≤ t) :
    (assemble v).size ≤ Fintype.card J * (t + Fintype.card J + 3) := by
  let e := Address.number J
  have h := size_bundle (fun j => v (e.symm j)) (fun _ => ht _)
  rw [assemble, size_thenNet, size_route, Fintype.card_fin]
  rw [show t + Fintype.card J + 3 = (t + Fintype.card J + 1)+2 by omega, Nat.mul_add,
    Nat.mul_two]
  exact Nat.add_le_add (Nat.add_le_add_right h _) (Nat.le_refl _) |>.trans_eq (Nat.add_assoc _ _ _)

def field (i : I) (x : Bits (Bank I w)) : Bits (Arithmetic.Z w) := fun j => x (i,j)

def read (x : Bits (Bank I w)) : I → ℤ := fun i => signedValue (field i x)

@[simp] theorem card_bank (J : Type) [Fintype J] [Address J] (w : ℕ) :
    Fintype.card (Bank J w) = Fintype.card J * (1+w) := by
  simp [Bank,Arithmetic.Z,Signed]

variable (v : I → Network D (Arithmetic.Z w)) (p : J → Expr I)

def batch : Network D (Bank J w) :=
  assemble fun a => ((p a.1).build v).thenNet (bit a.2)

omit [Fintype J] [DecidableEq J] in
def transfer (p : J → Expr I) (r : I → ℤ) : J → ℤ := fun j => eval r (p j)

theorem batch_eval (r : I → ℤ) (x : Bits D)
    (hv : ∀ i, signedValue ((v i).run x) = r i) (h : Small k r)
    (hw : ∀ j, (k+1)*(p j).weight < w) :
    read ((batch v p).run x) = transfer p r := by
  funext j
  have he : field j ((batch v p).run x) = ((p j).build v).run x := by
    funext a
    simp [field, batch]
  rw [read, he]
  exact build_eval v r x hv h _ (hw j)

def batchCost (j w t size : ℕ) :=
  let c := j * (1+w)
  c * ((size * nodeCost w t + 1 + (1+w)) + c + 3)

theorem batch_size (ht : ∀ i, (v i).size ≤ t) (hp : ∀ j, (p j).weight ≤ size) :
    (batch v p).size ≤ batchCost (Fintype.card J) w t size := by
  unfold batch batchCost
  rw [← card_bank]
  apply assemble_size
  intro a
  rw [size_thenNet, size_bit, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    ((build_size v ht _).trans (Nat.mul_le_mul_right _ (hp _))) _) _

variable [Fintype I] [DecidableEq I]

def selectField (w : ℕ) (i : I) : Network (Bank I w) (Arithmetic.Z w) :=
  route (fun j => (i,j))

def transition (w : ℕ) (p : J → Expr I) : Network (Bank I w) (Bank J w) :=
  batch (selectField w) p

theorem transition_eval (x : Bits (Bank I w)) (h : Small k (read x))
    (hw : ∀ j, (k+1)*(p j).weight < w) :
    read ((transition w p).run x) = transfer p (read x) :=
  batch_eval _ _ _ _ (fun _ => rfl) h hw

theorem transition_size (w : ℕ) (hp : ∀ j, (p j).weight ≤ size) :
    (transition w p).size ≤ batchCost (Fintype.card J) w (1+w) size := by
  apply batch_size _ _ _ hp
  intro i
  simp [selectField,Arithmetic.Z,Signed]

end Expr
end CoulombDynamics.Leaf
