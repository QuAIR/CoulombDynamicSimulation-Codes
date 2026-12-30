module

public import CoulombDynamics.Leaf.BankFactory
public import CoulombDynamics.Leaf.Source

/-!
# Exact fields at each location of the split-source scan

An electronic position is generated directly from its offset. At a
source position all four input words and the replication denominator
are recovered without overflow. The zero source needs no data read.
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

variable {p : Parameters} {T : ℝ} {b n L R H : ℕ} {r : ScalarSample p T b}

theorem electronic_word (r : ScalarSample p T b) (y : Bank p.sources)
    (L R : ℕ) (i : Fin n) :
    StaticSource.single r n L R y (Uniform.labelOrder r n (.inl i)) =
      Window.electron R i.val := by
  rw [StaticSource.single,Uniform.labelOrder_electron,ite_eq_left i.isLt]

theorem dummy_word (r : ScalarSample p T b) (n L R : ℕ) (y : Bank p.sources) :
    StaticSource.single r n L R y (Uniform.labelOrder r n (.inr none)) =
      StaticSource.fields R 0 1 0 := by
  rw [StaticSource.single,Uniform.labelOrder_source,Uniform.replicaOrder_dummy,
    Nat.add_zero,ite_eq_right (lt_irrefl n),Nat.sub_self]
  rfl

theorem exact_fields (y : Bank p.sources) (hy : y = slots r L) (hL : 2*r.records n ≤ 2^L)
    (hr : r.records n ≤ 2^H) (hR : b+H+2 ≤ R) (x : r.Replica) :
    let f := StaticSource.single r n L R y (Uniform.labelOrder r n (.inr x))
    value (Source.readNum f) = Source.numerator r x ∧
    value (Source.readDen f) = Source.denominator r x ∧
    0 < value (Source.readDen f) ∧
    ∀ j, signedValue (Source.readCoord f j) = Source.coordinate r x j := by
  rw [hy,StaticSource.single_eq r hL,Equiv.symm_apply_apply]
  exact ⟨Source.exact_num r hr hR x,Source.exact_den r hr hR x,
    (Source.denominator_pos r x).trans_eq (Source.exact_den r hr hR x).symm,
    Source.exact_coord r (by omega) x⟩

end CoulombDynamics.Leaf.Direct
