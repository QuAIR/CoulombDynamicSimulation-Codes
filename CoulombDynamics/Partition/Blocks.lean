module

public import CoulombDynamics.Partition.Schema

/-!
# Packed arrays with disjoint intervals and arbitrary holes

Rows are addressed by physical offsets. A recursive call may leave holes
for an inactive tag, a rejected coloring, or the remainder of an integer
division. None of these holes must be moved to the end of the bank.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution Finset
open scoped Classical

structure Blocks {J : Type} (S : ℕ) (L : J → ℕ) where
  start : J → ℕ
  positive : ∀ j, 0 < L j
  fits : ∀ j, start j + L j ≤ S
  apart : ∀ j k, j ≠ k → start j + L j ≤ start k ∨ start k + L k ≤ start j

namespace Blocks

variable {J A : Type} {S : ℕ} {L : J → ℕ} (B : Blocks S L)

def inside (i : Fin S) (j : J) := B.start j ≤ i.val ∧ i.val < B.start j + L j

def gap (i : Fin S) := ∀ j, ¬B.inside i j

def atRow (j : J) (q : Fin (L j)) : Fin S :=
  ⟨B.start j + q.val,(Nat.add_lt_add_left q.isLt _).trans_le (B.fits j)⟩

def head (j : J) : Fin S := ⟨B.start j,lt_of_lt_of_le
  (Nat.lt_add_of_pos_right (B.positive j)) (B.fits j)⟩

def last (j : J) : Fin S := B.atRow j ⟨L j - 1,by have := B.positive j; omega⟩

theorem head_inside (j : J) : B.inside (B.head j) j :=
  ⟨le_rfl,Nat.lt_add_of_pos_right (B.positive j)⟩

theorem row_inside (j : J) (q : Fin (L j)) : B.inside (B.atRow j q) j :=
  ⟨Nat.le_add_right .., Nat.add_lt_add_left q.isLt _⟩

theorem last_inside (j : J) : B.inside (B.last j) j := B.row_inside j _

theorem last_succ (j : J) : (B.last j).val + 1 = B.start j + L j := by
  change B.start j + (L j - 1) + 1 = _
  have := B.positive j
  omega

theorem between {i : Fin S} {j : J} (hi : B.inside i j) :
    B.head j ≤ i ∧ i ≤ B.last j := by
  unfold inside at hi
  have h := B.last_succ j
  exact ⟨hi.1, show i.val ≤ (B.last j).val by omega⟩

theorem inside_of_between {i : Fin S} {j : J} (ha : B.head j ≤ i) (hb : i ≤ B.last j) :
    B.inside i j := by
  have h := B.last_succ j
  exact ⟨ha,by rw [← h]; exact Nat.lt_succ_of_le hb⟩

theorem eq_of_inside {i : Fin S} {j k : J} (hj : B.inside i j) (hk : B.inside i k) : j = k := by
  by_contra hn
  have := B.apart j k hn
  unfold inside at hj hk
  omega

theorem row_exists {i : Fin S} {j : J} (hi : B.inside i j) :
    ∃ q, B.atRow j q = i := by
  unfold inside at hi
  exact ⟨⟨i.val-B.start j,by omega⟩,Fin.ext (Nat.add_sub_of_le hi.1)⟩

theorem cases_row (i : Fin S) : B.gap i ∨ ∃ j q, i = B.atRow j q := by
  by_cases h : B.gap i
  · exact .inl h
  simp only [gap,not_forall,not_not] at h
  obtain ⟨j,hj⟩ := h
  obtain ⟨q,hq⟩ := B.row_exists hj
  exact .inr ⟨j,q,hq.symm⟩

theorem head_injective : Function.Injective B.head := by
  intro i j h
  exact B.eq_of_inside (B.head_inside i) (h.symm ▸ B.head_inside j)

theorem start_injective : Function.Injective B.start :=
  fun _ _ h => B.head_injective (Fin.ext h)

def index : (Σ j, Fin (L j)) ↪ Fin S where
  toFun x := B.atRow x.1 x.2
  inj' := by
    rintro ⟨j,q⟩ ⟨k,r⟩ h
    change B.atRow j q = B.atRow k r at h
    have hj := B.row_inside j q
    rw [h] at hj
    have : j = k := B.eq_of_inside hj (B.row_inside k r)
    subst k
    exact congrArg (Sigma.mk j) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))

include B in
theorem size [Fintype J] : ∑ j, L j ≤ S := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_le_of_embedding B.index

include B in
theorem card [Fintype J] : Fintype.card J ≤ S := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective B.head B.head_injective

/-- The default can also be used for unused control rows. -/
def tabulate (d : A) (f : ∀ j, Fin (L j) → A) (i : Fin S) : A :=
  if h : ∃ z, B.index z = i then f h.choose.1 h.choose.2 else d

theorem tabulate_row (d : A) (f : ∀ j, Fin (L j) → A) (j : J) (q : Fin (L j)) :
    B.tabulate d f (B.atRow j q) = f j q := by
  have h : ∃ z, B.index z = B.atRow j q := ⟨⟨j,q⟩, rfl⟩
  have he : h.choose = ⟨j,q⟩ := B.index.injective h.choose_spec
  rw [tabulate,dite_eq_left h,he]

theorem tabulate_gap (d : A) (f : ∀ j, Fin (L j) → A) {i : Fin S} (hi : B.gap i) :
    B.tabulate d f i = d := by
  apply dite_eq_right
  rintro ⟨⟨j,q⟩,rfl⟩
  exact hi j (B.row_inside j q)

def write (f : ∀ j, Fin (L j) → Bits A) : Bits (Fin S × A) :=
  Function.uncurry (B.tabulate 0 f)

theorem write_row (f : ∀ j, Fin (L j) → Bits A) (j : J) (q : Fin (L j)) (a : A) :
    B.write f (B.atRow j q,a) = f j q a := by
  exact congrFun (B.tabulate_row _ _ _ _) a

theorem write_gap (f : ∀ j, Fin (L j) → Bits A) {i : Fin S} (hi : B.gap i) (a : A) :
    B.write f (i,a) = 0 := congrFun (B.tabulate_gap 0 f hi) a

def singleton {r : ℕ} (hr : 0 < r) (hs : r ≤ S) :
    Blocks S (fun _ : Unit => r) where
  start _ := 0
  positive _ := hr
  fits _ := by omega
  apart i j h := False.elim (h (Subsingleton.elim i j))

end Blocks

end CoulombDynamics.Partition.Window
