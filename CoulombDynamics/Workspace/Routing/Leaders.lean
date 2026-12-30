module

public import CoulombDynamics.Workspace.Routing.Mirror

/-!
# Direct enumeration of the pairs in a cyclic reflection

The indices satisfying i < c-i mod n form two intervals. Their lengths
and the j-th index take a constant number of natural number operations.
This also allows streaming the inverse without storing the forward list.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Routing

variable {n : ℕ}

def pairCount (n c : ℕ) := (c+1)/2 + (n-1-c)/2

def leader (c j : ℕ) := if j < (c+1)/2 then j else c+1+(j-(c+1)/2)

def leaders (c : Fin n) (j : Fin (pairCount n c.val)) : Fin n :=
  ⟨leader c.val j.val, by
    have h := j.isLt
    unfold pairCount at h
    unfold leader
    split <;> omega⟩

theorem leaders_mono (c : Fin n) : StrictMono (leaders c) := by
  intro i j h
  rw [Fin.lt_def]
  simp only [leaders,leader]
  split_ifs <;> omega

theorem reflection_lt (c i : Fin n) :
    i < c-i ↔ i.val < (c.val+1)/2 ∨ c.val < i.val ∧ 2*i.val < c.val+n := by
  rw [Fin.lt_def]
  by_cases h : i ≤ c
  · rw [Fin.sub_val_of_le h]
    omega
  rw [Fin.val_sub,Nat.mod_eq_of_lt (by omega)]
  omega

theorem reflection_orbits (c : Fin n) :
    orbits (fun i => c-i) = (List.finRange _).map (leaders c) := by
  refine ((List.sortedLT_finRange n).pairwise.filter _).eq_of_mem_iff
    ((List.sortedLT_finRange _).pairwise.map _ (fun _ _ h => leaders_mono c h)) ?_
  intro i
  rw [show ((List.finRange n).filter (fun i => decide (i < c-i))) =
    orbits (fun i => c-i) by rfl,mem_orbits,reflection_lt,List.mem_map]
  simp only [List.mem_finRange,true_and,Fin.ext_iff]
  constructor
  · rintro (h|⟨h₁,h₂⟩)
    · exact ⟨⟨i.val,by unfold pairCount; omega⟩,ite_eq_left h⟩
    refine ⟨⟨i.val-(c.val+1)+(c.val+1)/2,by unfold pairCount; omega⟩,?_⟩
    simp only [leaders,leader]
    split <;> omega
  rintro ⟨j,hj⟩
  have h := j.isLt
  unfold pairCount at h
  simp only [leaders,leader] at hj
  split at hj <;> omega

theorem reflection_length (c : Fin n) :
    (orbits (fun i => c-i)).length = pairCount n c.val := by simp [reflection_orbits]

theorem reflection_get (c : Fin n) (i : ℕ) (h : i < (orbits (fun j => c-j)).length) :
    ((orbits (fun j => c-j))[i]).val = leader c.val i := by
  simp [reflection_orbits,leaders]

theorem turn_reflection [NeZero n] (odd : Bool) :
    turn (n:=n) odd = fun i => (if odd then (0 : Fin n) else Fin.last (n-1) |>.cast
      (show n-1+1=n by have := NeZero.pos n; omega)) - i := by
  funext i
  apply Fin.ext
  rw [turn_val]
  cases odd
  · rw [Fin.sub_val_of_le (by simp [Fin.le_def]; omega)]
    simp
  simp only [↓reduceIte,Fin.val_zero,Fin.val_sub,Nat.add_zero]
  split
  · simp_all
  rw [Nat.mod_eq_of_lt (by omega)]

end CoulombDynamics.Workspace.Routing
