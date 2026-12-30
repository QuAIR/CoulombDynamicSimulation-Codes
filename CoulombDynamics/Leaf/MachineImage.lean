module

public import CoulombDynamics.Leaf.TapeSheet
public import CoulombDynamics.Leaf.Machine

/-!
# A finite register-machine image

The table has one tape per time and register. Replay uses only the
serialized state, a fixed seed network and the numerical wire orders.
The compiler accounts for replaying a row once per bit of its result.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Expr

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Workspace.Network

abbrev Image (I : Type) [Fintype I] (steps k : ℕ) :=
  Sheet (Fintype.card I) (Fintype.card (Fin steps × I)) k

namespace Image
variable {I D : Type} [Fintype I] [Address I] [DecidableEq I]
  [Fintype D] [DecidableEq D] {w t k steps : ℕ}

def pack (p : Updates I steps) (h : ∀ i j, (p i j).weight ≤ k) : Image I steps k :=
  Sheet.pack (fun a : Fin steps × I => p a.1 a.2) (fun a => h a.1 a.2)

def row (w : ℕ) (c : Image I steps k) (i : Fin steps) :
    Network (Bank I w) (Bank I w) :=
  let f := Sheet.replay (selectField (I:=I) w) (Fin steps × I) c
  assemble fun a => (f (i,a.1)).thenNet (bit a.2)

@[simp] theorem row_pack (w : ℕ) (p : Updates I steps)
    (h : ∀ i j, (p i j).weight ≤ k) (i : Fin steps) :
    row w (pack p h) i = transition w (p i) := by
  unfold row pack
  rw [Sheet.replay_pack]
  rfl

def replay (v : I → Network D (Arithmetic.Z w)) (c : Image I steps k) :
    Network D (Bank I w) :=
  (batch v (fun i => var i)).thenNet (loop (row w c))

@[simp] theorem replay_pack (v : I → Network D (Arithmetic.Z w)) (p : Updates I steps)
    (h : ∀ i j, (p i j).weight ≤ k) :
    replay v (pack p h) = program v p := by
  unfold replay
  rw [show row w (pack p h) = fun i => transition w (p i) from funext (row_pack w p h)]
  rfl

theorem size (v : I → Network D (Arithmetic.Z w)) (hv : ∀ i, (v i).size ≤ t)
    (p : Updates I steps) (h : ∀ i j, (p i j).weight ≤ k) :
    (replay v (pack p h)).size ≤ programCost (Fintype.card I) w t steps k := by
  rw [replay_pack]
  exact program_size v p hv h

def work (w : ℕ) (c : Image I steps k) :=
  (1+w) * Sheet.work (selectField (I:=I) w) c

def workBound (n steps k w : ℕ) :=
  (1+w) * Sheet.workBound n (steps*n) k w (1+w)

theorem work_le (w : ℕ) (c : Image I steps k) :
    work w c ≤ workBound (Fintype.card I) steps k w := by
  have h := Sheet.work_le (selectField (I:=I) w) (t:=1+w)
    (fun i => by simp [selectField,Arithmetic.Z,Signed]) c
  unfold work workBound
  refine Nat.mul_le_mul_left _ (h.trans_eq ?_)
  rw [Fintype.card_prod,Fintype.card_fin]

end Image
end CoulombDynamics.Leaf.Expr
