module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.TagCache
public import CoulombDynamics.Leaf.DirectPayload
public import CoulombDynamics.Leaf.BankFactory

/-!
# Generating one scan row at its numerical position

A quantum row uses the original electronic index directly. A source
row performs one lookup of the prefix column in the original input
slots. Neither row requires enumerating the split copies.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Direct

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Workspace CoulombDynamics.Partition
open CoulombDynamics.Workspace.Borrow.Lookup
open CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay

set_option synthInstance.maxSize 2048

attribute [local instance] sourceAddress

variable {p : Parameters} {T : ℝ} {b n L R : ℕ} {r : ScalarSample p T b}

def rowCount {s : ℕ} (n : ℕ) (y : Bank s) := n + (column y s + 1)

theorem rowCount_eq {y : Bank p.sources} (hy : y = slots r L) (hL : 2*r.records n ≤ 2^L) :
    rowCount n y = r.records n := by
  rw [hy,rowCount,← StaticSource.count r hL,ScalarSample.records,recordCount_eq]

def quantumLine (n : ℕ) (r : ScalarSample p T b) (hR : r.records n < 2^R)
    (D : Type) [Fintype D] [Address D] (i : Fin n) :
    Code.Labelled 2 (Scan.visit (electrons n r hR) (Scan.swapOne D)
      ((Address.number (Fin n)).symm (Fin.cast (Fintype.card_fin _).symm i))) :=
  Borrow.onEqual_labelled ((Scan.exchange_labelled D).onWires (Scan.target D i))
    (digits R i.val)

theorem sourceLine_eq (hR : r.records n < 2^R) {y : Bank p.sources}
    (hy : y = slots r L) (hL : 2*r.records n ≤ 2^L) (i : Fin (r.records n)) :
    Borrow.onEqual (Scan.addConstant (StaticSource.single r n L R y i)) (digits R i.val) =
      Scan.visit (labels n r hR) (fun j => Scan.addConstant (metadata n R r j))
        ((Address.number (Label n r.Replica)).symm i) := by
  rw [number_label,Scan.visit,hy,StaticSource.single_eq r hL]
  have he : labels n r hR ((Uniform.labelOrder r n).symm i) = digits R i.val := by
    change digits R ((Uniform.labelOrder r n) ((Uniform.labelOrder r n).symm i)).val = _
    rw [Equiv.apply_symm_apply]
  exact congrArg (Borrow.onEqual (Scan.addConstant
    (metadata n R r ((Uniform.labelOrder r n).symm i)))) he.symm

def sourceLine (hR : r.records n < 2^R) (y : Bank p.sources)
    (hy : y = slots r L) (hL : 2*r.records n ≤ 2^L) (i : Fin (rowCount n y)) :
    Code.Labelled 2 (Scan.visit (labels n r hR) (fun j => Scan.addConstant (metadata n R r j))
      ((Address.number (Label n r.Replica)).symm (Fin.cast (rowCount_eq hy hL) i))) :=
  let j := Fin.cast (rowCount_eq hy hL) i
  (TagWalk.constantRow (digits R i.val) (StaticSource.single r n L R y j)).cast
    (sourceLine_eq hR hy hL j)

end CoulombDynamics.Leaf.Direct
