module

public import CoulombDynamics.Workspace.Borrow.LineAccess

/-!
# Completing a padded list of endpoints in its own input cells

Each of the n supplied cells is one record number and a temporary flag.
Only the first 2k numbers carry information. The suffix and all flags
start at zero. The first sweep sets the flag at each supplied endpoint.
Writing a flag preserves the number in the same cell.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Listing.InPlace

open CoulombDynamics.FinalTime

abbrev Cell (n : ℕ) := Bool × Fin n
abbrev Table (n : ℕ) := Fin n → Cell n

variable {n k : ℕ} (e : Pairing n k)

def endpoint (j : Fin n) (h : j.val < 2*k) : Fin k × Bool :=
  (⟨j.val/2,by omega⟩,decide (j.val % 2 = 1))

theorem endpoint_front (hk : 2*k ≤ n) (x : Fin k × Bool) :
    endpoint (front hk x) (front_lt hk x) = x := by
  rcases x with ⟨i,b⟩
  cases b <;> simp [endpoint,front,pairs,Fin.ext_iff]
  omega

theorem front_endpoint (hk : 2*k ≤ n) (j : Fin n) (h : j.val < 2*k) :
    front hk (endpoint j h) = j := by
  obtain ⟨x,rfl⟩ := prefix_slot hk j h
  rw [endpoint_front]

def zero (i : Fin n) : Fin n := ⟨0,lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩

def raw : Table n := fun i =>
  (false,if hi : i.val < 2*k then e (endpoint i hi) else zero i)

theorem raw_front (x : Fin k × Bool) :
    raw e (front (pairing_bound e) x) = (false,e x) := by
  rw [raw,dite_eq_left (front_lt _ _),endpoint_front]

def markStep (state : ℕ × Table n) :=
  let i := state.1
  let x := state.2
  (i+1,if hi : i < n then
    let j := (x ⟨i,hi⟩).2
    Function.update x j (true,(x j).2)
  else x)

def after (x : Table n) (t : ℕ) := (markStep^[t] (0,x)).2

theorem mark_index (x : Table n) (t : ℕ) :
    (markStep^[t] (0,x)).1 = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',markStep]; exact congrArg Nat.succ ih

theorem after_step (x : Table n) (i : Fin n) :
    after x (i.val+1) =
      let j := (after x i.val i).2
      Function.update (after x i.val) j (true,(after x i.val j).2) := by
  unfold after
  rw [Function.iterate_succ_apply',markStep]
  simp only [mark_index,dite_eq_left i.isLt,Fin.eta]

theorem after_value (x : Table n) {t : ℕ} (ht : t ≤ n) (j : Fin n) :
    (after x t j).2 = (x j).2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [after_step x ⟨t,ht⟩]
    dsimp only
    rw [Function.update_apply]
    split
    · rename_i hj
      rw [← hj]
      exact ih (by omega)
    exact ih (by omega)

theorem after_flag {t : ℕ} (ht : t ≤ n) (j : Fin n) :
    (after (raw e) t j).1 = true ↔ ∃ i : Fin n, i.val < t ∧ (raw e i).2 = j := by
  induction t with
  | zero => simp [after,raw]
  | succ t ih =>
    rw [after_step _ ⟨t,ht⟩]
    dsimp only
    rw [after_value _ (by omega : t ≤ n)]
    rw [Function.update_apply]
    by_cases hj : (raw e ⟨t,ht⟩).2 = j
    · exact ⟨fun _ => ⟨⟨t,ht⟩,Nat.lt_succ_self _,hj⟩,
        fun _ => by rw [ite_eq_left hj.symm]⟩
    rw [ite_eq_right (Ne.symm hj)]
    refine (ih (by omega)).trans ⟨?_,?_⟩
    · rintro ⟨i,h,h'⟩
      exact ⟨i,by omega,h'⟩
    rintro ⟨i,h,h'⟩
    have hi : i.val ≠ t := fun h₀ => hj ((congrArg (fun u => (raw e u).2)
      (Fin.ext h₀.symm)).trans h')
    exact ⟨i,by omega,h'⟩

theorem marked (j : Fin n) :
    (after (raw e) (2*k) j).1 = true ↔ j ∈ Set.range e := by
  rw [after_flag e (pairing_bound e)]
  constructor
  · rintro ⟨i,hi,h⟩
    refine ⟨endpoint i hi,?_⟩
    simpa only [raw,dite_eq_left hi] using h
  rintro ⟨x,rfl⟩
  exact ⟨front (pairing_bound e) x,front_lt _ _,congrArg Prod.snd (raw_front e x)⟩

end CoulombDynamics.Workspace.Borrow.Listing.InPlace
