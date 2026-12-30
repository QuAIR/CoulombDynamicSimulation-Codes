module

public import CoulombDynamics.Workspace.Borrow.Physical
public import CoulombDynamics.Workspace.Borrow.DriverPort
public import CoulombDynamics.Partition.Addressed

/-!
# A paired invocation of the numerical window printer

The child word is exactly the expansion of the typed numerical listing.
Only its proofs use the existence of an embedding of the procedure bank.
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

structure ChildWord (A : Payload n m g w σ) (S Q q rate : ℕ) (δ : ℝ) where
  p : Program (Window.Array S w m g ⊕ Fin (S*rate))
  printable : Program.Printable rate p
  walk : Uniform.Walk S rate rate p
  port : Uniform.Stream.Port walk.code
  length : p.length ≤ S*rate
  runs : A.Runs p Q (q+1) (1/256) (32*δ)
    ((rate:ℝ)*(total n σ:ℝ)^2*Real.exp (-(Q:ℝ)/4))

def build_drive (hd : Window.Addressed leaf v) (hv : Window.Driver.budget leaf H ≤ v H)
    (A : Payload n m g w σ)
    (C : Window.Driver leaf (total n σ) Q (q+1) H m g w)
    (hS : 1 ≤ S) (hS' : S ≤ 2*total n σ)
    (hδ : 0 ≤ δ) (hδ' : 32*δ ≤ step Q)
    (hsrc : Program.Printable (leaf H) C.table)
    (hp : Window.Ready A.system Q (q+1) (1/256) (32*δ)
        (Real.exp (-(Q:ℝ)/4)) C.table) : ChildWord A S Q q (v H) δ := by
  have hc := hd C hS hS'
  refine ⟨C.resolve v S,hc.2.1 hsrc,C.walk v hS hS' hv,C.port v hS hS' hv,hc.2.2.2.1,
    by positivity,Instances.sends hc.2.2.2.2.2.1,?_⟩
  intro p hvalid hs
  exact cast_error (hc.2.2.2.2.2.2 A.system (ξ:=1/256) (T:=32*δ) (by norm_num)
    le_rfl (by positivity) hδ' hp p hvalid hs)

def build_branch (hd : Window.Addressed leaf v)
    (hv : Window.Driver.budget leaf (treeBits g Q) ≤ v (treeBits g Q))
    (A : Payload n m g (rowBits Q) σ)
    (C : Window.Driver leaf (total n σ) Q (q+1) (treeBits g Q) m g (rowBits Q))
    (hS : 1 ≤ S) (hS' : S ≤ 2*total n σ)
    (hδ : 0 ≤ δ) (hδ' : 32*δ ≤ step Q)
    (hsrc : Program.Printable (leaf (treeBits g Q)) C.table)
    (hp : Window.Ready A.system Q (q+1) (1/256) (32*δ)
        (Real.exp (-(Q:ℝ)/4)) C.table) :
    ChildWord A S Q q (childRate g v Q) δ := by
  rw [childRate,Overhead.subst_apply]
  exact build_drive hd hv A C hS hS' hδ hδ' hsrc hp

end CoulombDynamics.Workspace.Borrow
