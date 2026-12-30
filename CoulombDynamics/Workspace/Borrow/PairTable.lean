module

public import CoulombDynamics.Workspace.Borrow.Counter

/-!
# Rank from the supplied pair list

For each record number the first counter scan finds the position of
that number in the pair list, returning zero if it was not found. The
second counts unmatched records of smaller original number.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Listing

open CoulombDynamics.FinalTime Finset

variable {n k : ℕ} (e : Pairing n k)

def marks (i : Fin n) (j : Fin k) :=
  (if e (j,false) = i then 2*j.val+1 else 0) +
  (if e (j,true) = i then 2*j.val+2 else 0)

def mark (i : Fin n) := tally (marks e i)

theorem mark_on (x : Fin k × Bool) : mark e (e x) = (front (pairing_bound e) x).val + 1 := by
  obtain ⟨j,b⟩ := x
  rw [mark,tally_eq,Finset.sum_eq_single j]
  · cases b <;> simp [marks,e.injective.eq_iff,front,pairs]
  · intro l _ hl
    simp [marks,e.injective.eq_iff,hl]
  simp

theorem mark_off {i : Fin n} (hi : i ∉ Set.range e) : mark e i = 0 := by
  rw [mark,tally_eq]
  apply Finset.sum_eq_zero
  intro j _
  simp [marks,show e (j,false) ≠ i from fun h => hi ⟨_,h⟩,
    show e (j,true) ≠ i from fun h => hi ⟨_,h⟩]

theorem mark_zero (i : Fin n) : mark e i = 0 ↔ i ∉ Set.range e := by
  refine ⟨fun h => ?_,mark_off _⟩
  rintro ⟨x,rfl⟩
  rw [mark_on] at h
  omega

theorem mark_bound (i : Fin n) : mark e i ≤ n := by
  by_cases hi : i ∈ Set.range e
  · obtain ⟨x,rfl⟩ := hi
    rw [mark_on]
    exact (front _ x).isLt
  rw [mark_off _ hi]
  omega

def gaps (i : Fin n) := tally (fun j : Fin n => if j < i ∧ mark e j = 0 then 1 else 0)

def prior (i : Fin n) : Finset (Fin n) := univ.filter fun j => j < i ∧ j ∉ Set.range e

def free : Finset (Fin n) := (univ.map e)ᶜ

theorem gaps_eq (i : Fin n) : gaps e i = (prior e i).card := by
  simp only [gaps,tally_eq,mark_zero,prior,card_filter]

theorem free_count : (free e).card = n-2*k := by
  simp [free,Finset.card_compl,mul_comm]

theorem gaps_mono {i j : Fin n} (h : i < j) (hi : i ∉ Set.range e) : gaps e i < gaps e j := by
  rw [gaps_eq,gaps_eq]
  apply Finset.card_lt_card
  constructor
  · intro x hx
    obtain ⟨hx,hl,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hl.trans h,he⟩
  intro hn
  have he := hn (show i ∈ prior e j from mem_filter.mpr ⟨mem_univ _,h,hi⟩)
  exact lt_irrefl i (mem_filter.mp he).2.1

theorem gaps_bound (i : Fin n) : gaps e i ≤ n :=
  (gaps_eq e i).trans_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

theorem gaps_off {i : Fin n} (hi : i ∉ Set.range e) : gaps e i < n-2*k := by
  rw [gaps_eq,← free_count e]
  apply Finset.card_lt_card
  constructor
  · intro x hx
    apply Finset.mem_compl.mpr
    intro hm
    obtain ⟨j,_,he⟩ := Finset.mem_map.mp hm
    exact (Finset.mem_filter.mp hx).2.2 ⟨j,he⟩
  intro hn
  have h : i ∈ free e := by
    apply Finset.mem_compl.mpr
    intro hm
    obtain ⟨j,_,he⟩ := Finset.mem_map.mp hm
    exact hi ⟨j,he⟩
  exact lt_irrefl i (mem_filter.mp (hn h)).2.1

end CoulombDynamics.Workspace.Borrow.Listing
