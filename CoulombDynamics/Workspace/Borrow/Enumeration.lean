module

public import CoulombDynamics.Workspace.Borrow.PairTable

/-!
# Extending a bare pair list deterministically

This is the slower, small-memory way of supplying the read-only order.
Its nested scans are separate from the constant lookup count of the
per-gate translator. No fast random access to the complement is assumed.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Listing

open Execution Model CoulombDynamics.FinalTime

variable {n k : ℕ} (e : Pairing n k)

def ordinal (i : Fin n) : ℕ :=
  let x := mark e i
  if x = 0 then 2*k+gaps e i else x-1

theorem ordinal_on (x : Fin k × Bool) : ordinal e (e x) = (front (pairing_bound e) x).val := by
  simp [ordinal,mark_on]

theorem ordinal_off {i : Fin n} (hi : i ∉ Set.range e) : ordinal e i = 2*k+gaps e i := by
  simp [ordinal,mark_off _ hi]

theorem ordinal_lt (i : Fin n) : ordinal e i < n := by
  by_cases hi : i ∈ Set.range e
  · obtain ⟨x,rfl⟩ := hi
    rw [ordinal_on]
    exact (front _ _).isLt
  rw [ordinal_off _ hi]
  have := gaps_off e hi
  omega

theorem front_lt (hk : 2*k ≤ n) (x : Fin k × Bool) : (front hk x).val < 2*k := by
  obtain ⟨i,b⟩ := x
  cases b <;> simp [front,pairs]
  omega

theorem ordinal_injective : Function.Injective (ordinal e) := by
  intro i j h
  by_cases hi : i ∈ Set.range e
  · obtain ⟨x,rfl⟩ := hi
    rw [ordinal_on] at h
    by_cases hj : j ∈ Set.range e
    · obtain ⟨y,rfl⟩ := hj
      rw [ordinal_on] at h
      exact congrArg e ((front _).injective (Fin.ext h))
    rw [ordinal_off _ hj] at h
    exact False.elim (not_le_of_gt (front_lt _ x) (h.symm ▸ Nat.le_add_right _ _))
  rw [ordinal_off _ hi] at h
  by_cases hj : j ∈ Set.range e
  · obtain ⟨y,rfl⟩ := hj
    rw [ordinal_on] at h
    have := front_lt (pairing_bound e) y
    omega
  rw [ordinal_off _ hj] at h
  rcases lt_trichotomy i j with hl|rfl|hl
  · have := gaps_mono e hl hi
    omega
  · rfl
  have := gaps_mono e hl hj
  omega

def rank (i : Fin n) : Fin n := ⟨ordinal e i,ordinal_lt e i⟩

theorem rank_bijective : Function.Bijective (rank e) :=
  Finite.injective_iff_bijective.mp (fun _ _ h => ordinal_injective e (congrArg Fin.val h))

def lookup (j : Fin n) : ℕ :=
  tally (fun i : Fin n => if rank e i = j then i.val else 0)

theorem lookup_rank (i : Fin n) : lookup e (rank e i) = i.val := by
  simp [lookup,tally_eq,(rank_bijective e).1.eq_iff]

theorem lookup_lt (j : Fin n) : lookup e j < n := by
  obtain ⟨i,rfl⟩ := (rank_bijective e).2 j
  rw [lookup_rank]
  exact i.isLt

def order : Fin n ↪ Fin n where
  toFun j := ⟨lookup e j,lookup_lt e j⟩
  inj' := by
    intro x y h
    obtain ⟨i,rfl⟩ := (rank_bijective e).2 x
    obtain ⟨j,rfl⟩ := (rank_bijective e).2 y
    have hh : lookup e (rank e i) = lookup e (rank e j) := congrArg Fin.val h
    rw [lookup_rank,lookup_rank] at hh
    exact congrArg (rank e) (Fin.ext hh)

theorem order_rank (i : Fin n) : order e (rank e i) = i := Fin.ext (lookup_rank e i)

theorem rank_order (i : Fin n) : rank e (order e i) = i :=
  (order e).injective (order_rank e (order e i))

theorem covers : read (pairing_bound e) (order e) = e := by
  apply Function.Embedding.ext
  intro x
  have he : rank e (e x) = front (pairing_bound e) x := Fin.ext (ordinal_on e x)
  change order e (front _ x) = _
  rw [← he,order_rank]

theorem cursor_bounds {Q : ℕ} (h : n ≤ 2^Q) (i : Fin n) :
    k ≤ 2^Q ∧ mark e i ≤ 2^Q ∧ gaps e i ≤ 2^Q ∧ ordinal e i < 2^Q ∧ lookup e i < 2^Q :=
  ⟨by have := pairing_bound e; omega,(mark_bound e i).trans h,(gaps_bound e i).trans h,
    (ordinal_lt e i).trans_le h,(lookup_lt e i).trans_le h⟩

theorem all_pairs {m g w d : ℕ} {p : Parameters} {T ε G : ℝ} (hk : 2*k ≤ n)
    (h : AtDepth (Paired (donors n k hk)) (lab p T : Op n m g) ε w G d) :
    ∃ a : Program (Wires n (RecordWires m g) (Fin w)), (a.length:ℝ) ≤ G ∧ RunsIn a d ∧
      ∀ e : Pairing n k,
        Clean (legal n m g _) (Paired e) (mapProgram k (order e) a) (lab p T) ε ∧
        (mapProgram k (order e) a).length = a.length ∧ RunsIn (mapProgram k (order e) a) d := by
  obtain ⟨a,hg,hd,ha⟩ := uniform hk h
  refine ⟨a,hg,hd,fun e => ?_⟩
  simpa only [covers e] using ha (order e)

end CoulombDynamics.Workspace.Borrow.Listing
