module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Batch

/-!
# Iteration of bounded integer updates

The invariant bounds the values only at the start of each iteration.
Temporary values inside a transition are covered by the expression
weight. The width need not grow with the number of updates.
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

variable {I D : Type} [Fintype D] [DecidableEq D] [Fintype I] [Address I] [DecidableEq I]
  {w t k size steps : ℕ}

abbrev Updates (I : Type) (steps : ℕ) := Fin steps → I → Expr I

def machine (w : ℕ) (p : Updates I steps) : Network (Bank I w) (Bank I w) :=
  loop fun i => transition w (p i)

def machineCost (j w steps size : ℕ) :=
  let c := j * (1+w)
  c+steps*(batchCost j w (1+w) size+c)

theorem machine_size (w : ℕ) (p : Updates I steps) (hp : ∀ i j, (p i j).weight ≤ size) :
    (machine w p).size ≤ machineCost (Fintype.card I) w steps size := by
  have h := size_loop (fun i => transition w (p i)) (fun i => transition_size (p i) w (hp i))
  rw [card_bank] at h
  exact h

theorem machine_run (x : Bits (Bank I w)) (p : Updates I steps)
    (P : ℕ → (I → ℤ) → Prop) (h : P 0 (read x))
    (hw : ∀ i j, (k+1)*(p i j).weight < w)
    (hs : ∀ i : Fin steps, ∀ r, P i.val r → Small k r ∧ P (i.val+1) (transfer (p i) r)) :
    P steps (read ((machine w p).run x)) := by
  refine loop_invariant _ x (fun i y => P i (read y)) h ?_
  intro i y hy
  obtain ⟨hb,ht⟩ := hs i (read y) hy
  rw [transition_eval _ _ hb (hw i)]
  exact ht

def program (v : I → Network D (Arithmetic.Z w)) (p : Updates I steps) :
    Network D (Bank I w) :=
  (batch v (fun i => var i)).thenNet (machine w p)

def programCost (j w t steps size : ℕ) :=
  batchCost j w t 1 + machineCost j w steps size + j*(1+w)

theorem program_size (v : I → Network D (Arithmetic.Z w)) (p : Updates I steps)
    (ht : ∀ i, (v i).size ≤ t) (hp : ∀ i j, (p i j).weight ≤ size) :
    (program v p).size ≤ programCost (Fintype.card I) w t steps size := by
  rw [program, size_thenNet, card_bank]
  have ha := batch_size (size:=1) v (fun i => var i) ht (fun _ => le_rfl)
  exact Nat.add_le_add_right (Nat.add_le_add ha (machine_size w p hp)) _

theorem program_run (v : I → Network D (Arithmetic.Z w)) (p : Updates I steps)
    (x : Bits D) (P : ℕ → (I → ℤ) → Prop)
    (h : P 0 (fun i => signedValue ((v i).run x)))
    (hw : ∀ i j, (k+1)*(p i j).weight < w)
    (hs : ∀ i : Fin steps, ∀ r, P i.val r → Small k r ∧ P (i.val+1) (transfer (p i) r)) :
    P steps (read ((program v p).run x)) := by
  rw [program,run_thenNet]
  apply machine_run _ p P _ hw hs
  have he : read ((batch v (fun i => var i)).run x) =
      fun i => signedValue ((v i).run x) := by
    funext i
    apply congrArg signedValue
    funext j
    simp [batch,field,build]
  rwa [he]

end Expr
end CoulombDynamics.Leaf
