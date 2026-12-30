module

public import CoulombDynamics.Leaf.TagWalk
public import CoulombDynamics.Uniform.SourceIndex
public import CoulombDynamics.Execution.Address

/-!
# Direct indexing of the two physical scan loops

The streaming interface takes a numerical position, without traversing
the list of all earlier wire addresses. Reindexing uses only the size
of the table and carries an equality proof for the decoded stream.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Uniform
open CoulombDynamics.Model CoulombDynamics.Frame

namespace TagWalk

variable {I A : Type} [Fintype I] [Address I] {w k : ℕ}

theorem loop_cast {X : Type} {n m : ℕ} (f : Fin m → Uniform.Stream X) (e : n = m) :
    Uniform.Stream.loop n (fun i => f (Fin.cast e i)) = Uniform.Stream.loop m f := by
  subst n
  rfl

theorem ordered_eq {X : Type} (f : I → Uniform.Stream X) :
    Uniform.Stream.ordered (Address.entries I) f =
      Uniform.Stream.loop (Fintype.card I) (fun i => f ((Address.number I).symm i)) := by
  unfold Uniform.Stream.ordered
  refine Eq.trans ?_ (loop_cast (fun i => f ((Address.number I).symm i)) (Address.length I))
  congr 1
  funext i
  apply congrArg f
  apply Option.some.inj
  refine Eq.trans ?_ (Address.forward (X:=I) (Fin.cast (Address.length I) i))
  rw [Fin.val_cast,List.getElem?_eq_getElem i.isLt]
  rfl

def rows (f : I → Code A) (e : k = Fintype.card I)
    (a : ∀ i : Fin k, Code.Labelled w (f ((Address.number I).symm (Fin.cast e i)))) :
    Uniform.Annotated w (Uniform.Stream.ordered (Address.entries I) (fun i => .leaf (f i))) :=
  let g := fun i => Uniform.Stream.leaf (f ((Address.number I).symm i))
  (Uniform.Annotated.loop (n:=k) (f:=fun i => g (Fin.cast e i))
    (fun i => Uniform.Annotated.leaf (a i))).cast
    ((loop_cast g e).trans (ordered_eq (fun i => Uniform.Stream.leaf (f i))).symm)

end TagWalk

namespace Direct

variable {p : Parameters} {T : ℝ} {b : ℕ} (r : ScalarSample p T b)

local instance sourceAddress : Address r.Replica := ⟨_,Uniform.replicaOrder r⟩

theorem number_label (n : ℕ) : Address.number (Label n r.Replica) = Uniform.labelOrder r n :=
  rfl

theorem number_fin (n : ℕ) (i : Fin (Fintype.card (Fin n))) :
    ((Address.number (Fin n)).symm i).val = i.val := rfl

end Direct
end CoulombDynamics.Leaf
