module

public import CoulombDynamics.Workspace.Borrow.BuiltDrive
public import CoulombDynamics.Uniform.Stream.Tagged

/-!
# Matching a numerical window port to the labelled word

Physical correctness is inherited from the exact compiler. The
extra field requires the *same* control tree after erasing labels.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Partition CoulombDynamics.FinalTime
open CoulombDynamics.Partition.ColorWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 600000

variable {n m g q Q S w H : ℕ} {δ : ℝ} {leaf v : Overhead} {σ : Type} [Fintype σ]

structure MarkedChild (A : Payload n m g w σ) (S Q q rate : ℕ) (δ : ℝ)
    extends ChildWord A S Q q rate δ where
  marked : Uniform.Marked rate walk.code

namespace MarkedChild

variable {A : Payload n m g w σ}

/-- Changing the expression for the same register width preserves
the entire labelled reply, in both directions and at every index. -/
def reindex {a c : ℕ} (h : a = c) (y : MarkedChild A S Q q c δ) :
    MarkedChild A S Q q a δ := by
  rw [h]
  exact y

theorem reindex_port {a c : ℕ} (h : a = c) (y : MarkedChild A S Q q c δ)
    (B : ℕ) (rev : Bool) (j : ℕ) :
    HEq (y.marked.port.ask B rev j) ((reindex h y).marked.port.ask B rev j) := by
  cases h
  rfl

end MarkedChild

def marked_branch (hd : Window.Addressed leaf v)
    (hv : Window.Driver.budget leaf (treeBits g Q) ≤ v (treeBits g Q))
    (A : Payload n m g (rowBits Q) σ)
    (C : Window.Driver leaf (total n σ) Q (q+1) (treeBits g Q) m g (rowBits Q))
    (hS : 1 ≤ S) (hS' : S ≤ 2*total n σ)
    (hδ : 0 ≤ δ) (hδ' : 32*δ ≤ step Q)
    (hsrc : Program.Labelled (leaf (treeBits g Q)) C.table)
    (y : Uniform.Marked (v (treeBits g Q)) (C.walk v hS hS' hv).code)
    (hp : Window.Ready A.system Q (q+1) (1/256) (32*δ)
        (Real.exp (-(Q:ℝ)/4)) C.table) :
    MarkedChild A S Q q (childRate g v Q) δ := by
  exact MarkedChild.reindex (Overhead.subst_apply v (treeBits g) Q)
    ⟨build_drive hd hv A C hS hS' hδ hδ' hsrc.printable hp,y⟩

end CoulombDynamics.Workspace.Borrow
