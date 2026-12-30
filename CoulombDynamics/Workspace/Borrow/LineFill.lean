module

public import CoulombDynamics.Workspace.Borrow.LineMarks

/-!
# Completing the line order in a left-to-right sweep

The second cursor always points to the next available suffix cell.
An unmarked label is written once, preserving the flag of the
destination cell. The new label is exactly the inverse rank computed
by the slower counter specification.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Listing.InPlace

open CoulombDynamics.FinalTime Finset

variable {n k : ℕ} (e : Pairing n k)

def increment (i : Fin n) := if mark e i = 0 then 1 else 0

def next (t : ℕ) := 2*k + remaining (increment e) t

theorem next_blank (i : Fin n) : next e i.val = 2*k + gaps e i := by
  rw [next,remaining,Finset.sum_filter,gaps,tally_eq]
  apply congrArg (2*k+·)
  apply Finset.sum_congr rfl
  intro j _
  simp only [increment,Fin.lt_def,ite_and]

theorem next_step (i : Fin n) :
    next e (i.val+1) = next e i.val + increment e i := by
  rw [next,next,remaining_step _ _ i.isLt]
  simp only [Fin.eta]
  omega

theorem next_le (t : ℕ) : next e t ≤ n := by
  have hh : remaining (increment e) t ≤ (free e).card := by
    rw [remaining]
    calc
      _ ≤ ∑ i : Fin n, increment e i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = _ := by
        rw [show free e = univ.filter (fun i => i ∉ Set.range e) by
          ext i
          simp [free,Set.mem_range]]
        simp only [increment,mark_zero,Finset.card_filter]
  rw [free_count] at hh
  have := pairing_bound e
  unfold next
  omega

structure State (n : ℕ) where
  cursor : ℕ
  dst : ℕ
  line : Table n

def sweep (s : State n) : State n :=
  if hi : s.cursor < n then
    let i : Fin n := ⟨s.cursor,hi⟩
    if (s.line i).1 then ⟨s.cursor+1,s.dst,s.line⟩
    else if hj : s.dst < n then
      let j : Fin n := ⟨s.dst,hj⟩
      ⟨s.cursor+1,s.dst+1,Function.update s.line j ((s.line j).1,i)⟩
    else s
  else s

def setup (k : ℕ) (x : Table n) : State n := ⟨0,2*k,after x (2*k)⟩

structure Phase (t : ℕ) (s : State n) : Prop where
  index : s.cursor = t
  counter : s.dst = next e t
  flags : ∀ i, (s.line i).1 = true ↔ i ∈ Set.range e
  ready : ∀ i, i.val < t ∨ i ∈ Set.range e → (s.line (rank e i)).2 = i

theorem start : Phase e 0 (setup k (raw e)) := by
  refine ⟨rfl,by simp [setup,next,remaining],marked e,?_⟩
  intro i h
  obtain ⟨x,rfl⟩ := h.resolve_left (Nat.not_lt_zero _)
  have hr : rank e (e x) = front (pairing_bound e) x := Fin.ext (ordinal_on e x)
  rw [hr,setup]
  exact (after_value (raw e) (pairing_bound e) _).trans (congrArg Prod.snd (raw_front e x))

theorem advance {t : ℕ} {s : State n} (h : Phase e t s) (ht : t < n) :
    Phase e (t+1) (sweep s) := by
  obtain ⟨rfl,hc,hf,hr⟩ := h
  let i : Fin n := ⟨s.cursor,ht⟩
  rw [sweep,dite_eq_left ht]
  by_cases hi : i ∈ Set.range e
  · rw [ite_eq_left ((hf i).mpr hi)]
    refine ⟨rfl,?_,hf,?_⟩
    · rw [next_step e i,increment,ite_eq_right (mt (mark_zero e i).mp (not_not_intro hi)),
        Nat.add_zero]
      exact hc
    intro j hj
    apply hr
    rcases hj with h|h
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h'|h'
      · exact Or.inl h'
      exact Or.inr ((show j = i from Fin.ext h') ▸ hi)
    exact Or.inr h
  have hd : s.dst = (rank e i).val :=
    hc.trans ((next_blank e i).trans (ordinal_off e hi).symm)
  have hj : s.dst < n := hd.trans_lt (rank e i).isLt
  have hh : (⟨s.dst,hj⟩ : Fin n) = rank e i := Fin.ext hd
  rw [ite_eq_right (mt (hf i).mp hi),dite_eq_left hj]
  dsimp only
  rw [hh]
  refine ⟨rfl,?_,?_,?_⟩
  · rw [next_step e i,increment,ite_eq_left (mark_off e hi)]
    exact congrArg Nat.succ hc
  · intro j
    simp only [Function.update_apply]
    split
    · rename_i h
      rw [← h]
      exact hf _
    exact hf _
  intro j h
  by_cases he : j = i
  · subst j
    simp only [Function.update_self]
    rfl
  simp only [Function.update_of_ne ((rank_bijective e).1.ne he)]
  apply hr
  exact h.imp_left (fun hj => lt_of_le_of_ne (Nat.lt_succ_iff.mp hj)
    (fun he' => he (Fin.ext he')))

theorem state (t : ℕ) (ht : t ≤ n) : Phase e t (sweep^[t] (setup k (raw e))) := by
  induction t with
  | zero => exact start e
  | succ t ih => rw [Function.iterate_succ_apply']; exact advance e (ih (by omega)) ht

def filled (k : ℕ) (x : Table n) := (sweep^[n] (setup k x)).line

theorem filled_eq (i : Fin n) : (filled k (raw e) i).2 = order e i := by
  obtain ⟨j,rfl⟩ := (rank_bijective e).2 i
  rw [order_rank]
  exact (state e n le_rfl).ready j (.inl j.isLt)

end CoulombDynamics.Workspace.Borrow.Listing.InPlace
