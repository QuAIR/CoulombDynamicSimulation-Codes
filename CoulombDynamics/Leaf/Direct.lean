module

public import CoulombDynamics.Leaf.ControlCost
public import CoulombDynamics.Uniform.SourceIndex

/-!
# A singleton catalog for the full physical table

Labels occupy distinct positions in the direct procedure. Summing over
the resulting roster therefore recovers the original generator at all
times. The second side of each physical position is permanently blank.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}



namespace Direct

variable {H R : ℕ} {u δ : ℝ} {h : 0 < r.beta}

def table (n : ℕ) (r : ScalarSample p T b) :
    Catalog (Label n r.Replica) (Label n r.Replica) :=
  Catalog.single (.inr none)

def order (n : ℕ) (r : ScalarSample p T b) : Fin (r.records n) ≃ Label n r.Replica :=
  (CoulombDynamics.Uniform.labelOrder r n).symm

abbrev roster (n : ℕ) (r : ScalarSample p T b) := (order n r).toEmbedding

theorem cluster_single (F : GeneratorTable n m g r.Replica) (t : ℝ)
    (s : Finset (Label n r.Replica)) :
    cluster (table n r).pack s F t = F s t := by
  simp [cluster,table,Catalog.single,Finset.sum_filter]

theorem generator (F : GeneratorTable n m g r.Replica) :
    (table n r).generator (roster n r) 1 F = FinalTime.generator F := by
  funext t
  unfold Catalog.generator activeSum FinalTime.generator
  exact Fintype.sum_equiv (order n r).finsetCongr _ _ fun s => by
    simp only [Nat.cast_one,one_pow,one_smul,cluster_single,Equiv.finsetCongr_apply,roster]

def branch (x : Config n m g) (i : Fin (2^d)) (j : Fin (2^s))
    (a : Rates.Path z (r.records n) n m q) :
    Branch z r n m g q (r.records n) d s where
  V := Label n r.Replica
  eqV := inferInstance
  count := r.records n
  den := 1
  catalog := table n r
  embedding := roster n r
  config := x
  clock := i
  ticket := j
  path := a

abbrev Store (m g q R : ℕ) :=
  (Choice q × RecordWires m g) ⊕ (Choice q × Window.Position R)

def slot (n : ℕ) (r : ScalarSample p T b) (f : Request (r.records n) q) :=
  f.focus (table n r) (roster n r)

def store (r : ScalarSample p T b) (R : ℕ) (x : Config n m g)
    (f : Request (r.records n) q) : Bits (Store m g q R) :=
  Sum.elim
    (fun i => Payload.data (slot n r f) x (i.1,false) i.2)
    (fun i => Payload.stat r (slot n r f) R (i.1,false) i.2)

theorem blank (n : ℕ) (r : ScalarSample p T b)
    (f : Request (r.records n) q) (j : Choice q) :
    Payload.item (slot n r f) (j,true) = none := by
  by_cases hj : ∃ k, f.Picks (r.records n) j.val k
  · obtain ⟨k,hk⟩ := hj
    exact (Request.item_hit (table n r) (roster n r) (j,true) hk).trans rfl
  · exact Request.item_miss (table n r) (roster n r) (j,true) hj

theorem slot_hit (n : ℕ) (r : ScalarSample p T b)
    (f : Request (r.records n) q) (j : Choice q) {k : ℕ}
    (hk : f.Picks (r.records n) j.val k) :
    Payload.item (slot n r f) (j,false) = some (order n r ⟨k,hk.lt⟩) :=
  (Request.item_hit (table n r) (roster n r) (j,false) hk).trans rfl

end Direct
end CoulombDynamics.Leaf
