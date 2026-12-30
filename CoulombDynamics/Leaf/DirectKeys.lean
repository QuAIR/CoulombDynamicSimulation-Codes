module

public import CoulombDynamics.Leaf.Direct
public import CoulombDynamics.Workspace.Cache.Walk

/-!
# From sorted roster entries to scan addresses

The unused address just above the last label denotes a miss. Only
successful entries must be distinct. This permits every invalid draw to
route to the same sentinel and keeps all unrequested records untouched.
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

def locate (j : Label n r.Replica) : Word R := digits R (order n r |>.symm j).val

include hR in
theorem locate_value (j : Label n r.Replica) :
    value (locate (R:=R) n r j) = ((order n r).symm j).val := by
  rw [locate,value_digits,Nat.mod_eq_of_lt (((order n r).symm j).isLt.trans hR)]

def labels (hR : r.records n < 2^R) : Label n r.Replica ↪ Word R where
  toFun := locate n r
  inj' a b h := by
    apply (order n r).symm.injective
    apply Fin.ext
    rw [← locate_value n r hR a,← locate_value n r hR b,h]

def electrons (hR : r.records n < 2^R) : Fin n ↪ Word R := Function.Embedding.inl.trans (labels n r hR)

variable (f : Request (r.records n) q) (j : Choice q)

def ordinal : ℕ :=
  if ∃ k, f.Picks (r.records n) j.val k then f.index (r.records n) j.val else r.records n

def key : Word R := digits R (ordinal n r f j)

include hR in
theorem key_value : value (key (R:=R) n r f j) = ordinal n r f j := by
  rw [key,value_digits,Nat.mod_eq_of_lt]
  unfold ordinal
  split
  next h =>
    obtain ⟨k,hk⟩ := h
    rw [hk.eq]
    exact hk.lt.trans hR
  · exact hR

theorem key_iff (a : Label n r.Replica) :
    key n r f j = labels n r hR a ↔ f.Picks (r.records n) j.val ((order n r).symm a).val := by
  constructor
  · intro hk
    have he := congrArg value hk
    change _ = value (locate n r a) at he
    rw [key_value n r hR,locate_value n r hR,ordinal] at he
    split at he
    next ho =>
      obtain ⟨_,hs⟩ := ho
      exact ⟨hs.valid,hs.small,he⟩
    · exact False.elim (((order n r).symm a).isLt.ne he.symm)
  · intro hk
    change digits _ _ = digits _ _
    rw [ordinal,ite_eq_left ⟨_,hk⟩,hk.eq]

theorem key_electron (i : Fin n) :
    key n r f j = electrons n r hR i ↔
      f.Picks (r.records n) j.val ((order n r).symm (.inl i)).val :=
  key_iff n r hR f j (.inl i)

theorem no_conflict (j k : Choice q) (i : Fin n)
    (hj : key n r f j = electrons n r hR i) (hk : key n r f k = electrons n r hR i) :
    j = k :=
  Fin.ext (((key_electron n r hR f j i).mp hj).injective ((key_electron n r hR f k i).mp hk))

theorem item_iff (a : Label n r.Replica) :
    Payload.item (slot n r f) (j,false) = some a ↔ key n r f j = labels n r hR a := by
  rw [key_iff]
  constructor
  · intro ha
    by_cases hh : ∃ k, f.Picks (r.records n) j.val k
    · obtain ⟨k,hk⟩ := hh
      have he := Option.some.inj ((slot_hit n r f j hk).symm.trans ha)
      rw [← he,Equiv.symm_apply_apply]
      exact hk
    · have hi := Request.item_miss (table n r) (roster n r) (j,false) hh
      exact False.elim (by have := hi.symm.trans ha; contradiction)
  · intro hk
    rw [slot_hit n r f j hk]
    exact congrArg some ((order n r).apply_symm_apply a)

end Direct
end CoulombDynamics.Leaf
