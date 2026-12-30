module

public import CoulombDynamics.Leaf.DirectKeys

/-!
# Semantics of the two direct cache scans

The classical scan uses every label. The quantum scan only visits
electrons. Source records therefore have zero quantum payload. The unused
table is recovered unchanged because a successful branch can only alter
records from the selected set.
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

variable (n : ℕ) (r : ScalarSample p T b) (hR : r.records n < 2^R)
    (f : Request (r.records n) q) (j : Choice q)

def metadata (n R : ℕ) (r : ScalarSample p T b)
    (a : Label n r.Replica) : Bits (Window.Position R) :=
  Payload.metadata r R (some a)

def cache (x : Bits (Data n (RecordWires m g))) (hR : r.records n < 2^R)
    (f : Request (r.records n) q) : Bits (Store m g q R) :=
  Sum.elim (Cache.answer (electrons n r hR) (Scan.row x) (key n r f))
    (Cache.answer (labels n r hR) (metadata n R r) (key n r f))

theorem static_row :
    Scan.row (Cache.answer (labels n r hR) (metadata n R r) (key n r f)) j =
      Payload.stat r (slot n r f) R (j,false) := by
  rw [Payload.stat]
  cases ha : Payload.item (slot n r f) (j,false) with
  | some a => exact Cache.answer_hit _ _ _ ((item_iff n r hR f j a).mp ha)
  | none =>
    apply Cache.answer_miss
    rintro ⟨a,ha'⟩
    have he := ha.symm.trans ((item_iff n r hR f j a).mpr ha'.symm)
    contradiction

theorem dynamic_row (x : Config n m g) :
    Scan.row (Cache.answer (electrons n r hR) (Scan.row (records n (recordCode m g) x))
      (key n r f)) j = Payload.data (slot n r f) x (j,false) := by
  rw [Payload.data]
  by_cases hh : key n r f j ∈ Set.range (electrons n r hR)
  · obtain ⟨i,hi⟩ := hh
    rw [Cache.answer_hit _ _ _ hi.symm,(item_iff n r hR f j (.inl i)).mpr hi.symm]
    rfl
  · rw [Cache.answer_miss _ _ _ hh]
    cases ha : Payload.item (slot n r f) (j,false) with
    | none => rfl
    | some a =>
      cases a with
      | inr => rfl
      | inl i => exact False.elim (hh ⟨i,((item_iff n r hR f j (.inl i)).mp ha).symm⟩)

theorem cache_eq (x : Config n m g) :
    cache n r (records n (recordCode m g) x) hR f = store r R x f := by
  funext i
  rcases i with ⟨j,c⟩|⟨j,c⟩
  · exact congrFun (dynamic_row n r hR f j x) c
  · exact congrFun (static_row n r hR f j) c

theorem clear_eq {x y : Config n m g}
    (hr : Respects (table n r).pack ((f.selected (r.records n)).map (roster n r)) x y) :
    Cache.clear (electrons n r hR) (records n (recordCode m g) x) (key n r f) =
      Cache.clear (electrons n r hR) (records n (recordCode m g) y) (key n r f) := by
  funext a
  rcases a with ⟨i,c⟩
  unfold Cache.clear
  dsimp only
  split
  · rfl
  next hn =>
    have he : y i = x i := by
      apply hr.outside
      intro hi
      obtain ⟨l,hl,he⟩ := Finset.mem_map.mp hi
      obtain ⟨k,hk,hk'⟩ := Request.Picks.exists_iff.mpr hl
      apply hn
      refine ⟨Fin.castLE (binarySize_ge _) ⟨k,hk⟩,
        (key_electron _ _ hR f _ i).mpr ?_⟩
      change f.Picks _ k _
      have he' : (order n r).symm (.inl i) = l := (order n r).symm_apply_eq.mpr he.symm
      rw [he']
      exact hk'
    change recordCode m g (x i) c = recordCode m g (y i) c
    rw [he]

end Direct
end CoulombDynamics.Leaf
