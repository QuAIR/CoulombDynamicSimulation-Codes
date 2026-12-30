module

public import CoulombDynamics.Partition.Layout
public import CoulombDynamics.Partition.TransitCost

/-!
# One padded leaf window per possible starting row

The number of copies of the small solver is static. Only a genuine
leaf head receives a nonzero input, and all unused windows remain zero.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N Q P w S L : ℕ} {J V σ : Type}

abbrev Slots (S L : ℕ) := Fin S × Fin L

def flat (i : Slots S L) := i.1.val * L + i.2.val

theorem flat_lt (i : Slots S L) : flat i < S * L := by
  refine lt_of_lt_of_le (Nat.add_lt_add_left i.2.isLt _) ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ i.1.isLt

theorem flat_injective : Function.Injective (flat (S := S) (L := L)) := by
  rintro ⟨i,j⟩ ⟨q,r⟩ h
  change i.val * L + j.val = q.val * L + r.val at h
  have hi : i = q := by
    apply Fin.ext
    rcases lt_trichotomy i.val q.val with hi|hi|hi
    · have ht := endOffset_le (u := L) hi
      unfold endOffset at ht
      omega
    · exact hi
    have ht := endOffset_le (u := L) hi
    unfold endOffset at ht
    omega
  subst q
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel h))

namespace Layout

variable (A : Layout N S J V) (D : System n m g N w σ V)

abbrev Leaves (Q : ℕ) := {j : J // ¬(A.span j).internal N Q}

abbrev Moved (Q : ℕ) := Σ j : A.Leaves Q, Fin (A.len j.val)

def origin (Q : ℕ) : A.Moved Q ↪ Fin S where
  toFun z := A.cells.atRow z.1.val z.2
  inj' := by
    rintro ⟨⟨j,hj⟩,q⟩ ⟨⟨k,hk⟩,r⟩ h
    have he : (⟨j,q⟩ : Σ j, Fin (A.len j)) = ⟨k,r⟩ := A.cells.index.injective h
    cases he
    rfl

def destination (Q : ℕ) : A.Moved Q ↪ Slots S (leafWidth Q) where
  toFun z := (A.cells.head z.1.val, Fin.castLE ((A.span _).small z.1.property).le z.2)
  inj' := by
    rintro ⟨j,q⟩ ⟨k,r⟩ h
    have he : j = k := Subtype.ext (A.cells.head_injective (congrArg Prod.fst h))
    subst k
    exact congrArg (Sigma.mk j) (Fin.ext (congrArg (fun i => i.2.val) h))

def leafCode (Q : ℕ) : Fin S → ℕ :=
  A.cells.tabulate 0 fun j q =>
    if (A.span j).internal N Q then 0 else A.cells.start j * leafWidth Q + q.val + 1

def retained (Q : ℕ) (x : A.States D) : Fin S → Bits (Row w m g) :=
  A.cells.tabulate 0 fun j q =>
    if (A.span j).internal N Q then A.packet D j (x j) q else 0

def leafWindow (Q : ℕ) (x : A.States D) (i : Fin S) : Bits (LeafBus Q w m g) :=
  if h : ∃ j : A.Leaves Q, A.cells.head j.val = i then
    D.encodeAt _ (A.fits h.choose.val) ((A.span _).small h.choose.property).le (x h.choose.val)
  else 0

def outgoing (Q : ℕ) (x : A.States D) (r : Slots S (leafWidth Q)) : Bits (Row w m g) :=
  fun a => A.leafWindow D Q x r.1 (r.2,a)

theorem leaf_head (Q : ℕ) (x : A.States D) (j : A.Leaves Q) :
    A.leafWindow D Q x (A.cells.head j.val) =
      D.encodeAt _ (A.fits j.val) ((A.span _).small j.property).le (x j.val) := by
  have h : ∃ i : A.Leaves Q, A.cells.head i.val = A.cells.head j.val := ⟨j,rfl⟩
  have he : h.choose = j := Subtype.ext (A.cells.head_injective h.choose_spec)
  rw [leafWindow,dite_eq_left h]
  exact congrArg (fun i : A.Leaves Q => D.encodeAt _ (A.fits i.val)
    ((A.span _).small i.property).le (x i.val)) he

theorem leaf_match (Q : ℕ) (x : A.States D) :
    Transit.Match flat (A.leafCode Q) (Function.curry (A.write D x)) (A.retained D Q x)
      0 (A.outgoing D Q x) := by
  refine Transit.match_links (A.origin Q) (A.destination Q) flat_injective ?_ ?_ ?_
  · rintro ⟨j,q⟩
    change A.leafCode Q (A.cells.atRow j.val q) = _ ∧
      A.retained D Q x (A.cells.atRow j.val q) = 0 ∧ _
    rw [leafCode,A.cells.tabulate_row,ite_eq_right j.property,retained,A.cells.tabulate_row,
      ite_eq_right j.property]
    refine ⟨rfl,rfl,?_⟩
    funext a
    change A.leafWindow D Q x (A.cells.head j.val) _ =
      A.write D x (A.cells.atRow j.val q,a)
    rw [A.leaf_head,A.write_row]
    rfl
  · intro i hi
    rcases A.cells.cases_row i with hg|⟨j,q,rfl⟩
    · rw [leafCode,A.cells.tabulate_gap _ _ hg,retained,A.cells.tabulate_gap _ _ hg]
      exact ⟨rfl,(funext fun a => A.cells.write_gap (fun j => A.packet D j (x j)) hg a).symm⟩
    have hj : (A.span j).internal N Q := by
      by_contra hn
      exact hi ⟨⟨⟨j,hn⟩,q⟩,rfl⟩
    rw [leafCode,A.cells.tabulate_row,ite_eq_left hj,retained,A.cells.tabulate_row,ite_eq_left hj]
    exact ⟨rfl,(funext fun a => A.write_row D x j q a).symm⟩
  rintro ⟨i,q⟩ hi
  by_cases h : ∃ j : A.Leaves Q, A.cells.head j.val = i
  · obtain ⟨j,rfl⟩ := h
    have hh : ¬ q.val < A.len j.val := by
      intro hq
      exact hi ⟨⟨j,⟨q.val,hq⟩⟩,rfl⟩
    funext a
    change A.leafWindow D Q x (A.cells.head j.val) (q,a) = 0
    rw [A.leaf_head]
    change row _ _ _ _ _ _ _ _ _ q.val a = 0
    rw [row,ite_eq_right hh]; rfl
  funext a
  change A.leafWindow D Q x i (q,a) = 0
  rw [leafWindow,dite_eq_right h]; rfl

end Layout

end CoulombDynamics.Partition.Window
