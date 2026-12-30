module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.LoanWalk
public import CoulombDynamics.Workspace.Borrow.PaletteWalk
public import CoulombDynamics.Workspace.Borrow.Top

/-!
# Indexed stream of a whole paired outer step

The construction is parametric in the child stream, which is never
converted to one large local burst. Beyond its own stack, the outer
controller uses fifty nested levels, independently of the array size.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Passes

open Execution CoulombDynamics.Uniform CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open CoulombDynamics.Frame (GeneratorTable)
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 750000

variable {n S m g a h Q q B w C r d : ℕ} {σ : Type} [Fintype σ] [Address σ] [DecidableEq σ]
    {F : GeneratorTable n m g σ} {T u δ : ℝ}

def price (D : Seed.BinaryField) (Q q B w m g C r : ℕ) :=
  runRate (2*Q*(q+1)*D.digits) (innerCount Q) (outerColors B Q)
    (scheduleRate D Q q B w m g C r)

def controller [NeZero S] [NeZero B]
    (hf : Packable q T F) (hu : 0 ≤ u) (hd : u+δ ≤ T)
    (order : σ ≃ Fin (Fintype.card σ)) (src : σ → Bits (Window.Position w)) (blank : Model.Record m g)
    (D : Seed.BinaryField) (z : Packed n σ → D.carrier) (hQ : 4 ≤ Q) (hB : 64 ≤ B)
    (hm : 1 ≤ m) (hS : S ≤ n/2) (hh : h ≤ n/2) (hs : h+S ≤ n/2)
    (hp : borrowSize D Q q B w m g S a ≤ h)
    {p : Program (Window.Array S w m g ⊕ Fin a)} (y : Walk S r d p)
    (hw : n/2 ≤ 2^w) (hN : total n σ ≤ C*n) :
    Walk n (price D Q q B w m g C r) (d+50)
      (top hf hu hd order src blank D z hQ hB hm hS hh hs hp p) :=
  runWalk D hQ hB _ (schedule ((hf.shift hu hd).data order src blank)
    D z hm hS hh hs hB hp y hw hN)

end CoulombDynamics.Workspace.Borrow.Passes
