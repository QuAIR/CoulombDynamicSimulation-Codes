module

public import CoulombDynamics.Workspace.Borrow.LineController

/-!
# Space and table traffic for line-order completion

A transition records two probes and at most one write. Four persistent
words hold n, 2k and the cursors. Three address words, three cell words
and one write-enable bit suffice for a transition. Cell marks share the
supplied input words, which are restored before termination.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Listing.InPlace

open CoulombDynamics.FinalTime

variable {n k b : ℕ}

def pack (x : Cell n) := if x.1 then n+x.2.val else x.2.val

theorem pack_lt (hn : n ≤ 2^b) (x : Cell n) : pack x < 2^(b+1) := by
  have := x.2.isLt
  rw [pack,pow_succ]
  split <;> omega

theorem pack_inj : Function.Injective (pack (n:=n)) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  cases u <;> cases v <;> simp [pack,Fin.ext_iff] at * <;> omega

def workWords (n r d : ℕ) (i j : Fin n) (x y : Cell n)
    (c : ℕ × Option (Fin n × Cell n)) : Fin 11 → ℕ :=
  ![n,r,i.val,d,j.val,c.1,(c.2.getD (i,x)).1.val,pack x,pack y,
    pack (c.2.getD (i,x)).2,if c.2.isSome then 1 else 0]

theorem registers (i j : Fin n) (x y : Cell n) (c : ℕ × Option (Fin n × Cell n))
    {r d : ℕ} (hn : n ≤ 2^b) (hr : r ≤ n) (hd : d ≤ n) (hc : c.1 ≤ n) :
    ∀ a, workWords n r d i j x y c a < 2^(b+1) := by
  have hx := pack_lt hn x
  have hy := pack_lt hn y
  have hz := pack_lt hn (c.2.getD (i,x)).2
  have hi := i.isLt
  have hj := j.isLt
  have hk := (c.2.getD (i,x)).1.isLt
  have h1 : 1 < 2^(b+1) := Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  have hh : n < 2^(b+1) := by rw [pow_succ]; omega
  intro a
  fin_cases a
  · exact hh
  · exact hr.trans_lt hh
  · exact hi.trans hh
  · exact hd.trans_lt hh
  · exact hj.trans hh
  · exact hc.trans_lt hh
  · exact hk.trans hh
  · exact hx
  · exact hy
  · exact hz
  change (if c.2.isSome then 1 else 0) < 2^(b+1)
  split <;> omega

def accesses (s : State n) (command : Fin n → Action n) : List (Fin n) :=
  if h : s.cursor < n then
    let i : Fin n := ⟨s.cursor,h⟩
    let act := command i
    let x := s.line i
    let j := act.follow x
    let c := act.commit x (s.line j)
    [i,j] ++ c.2.toList.map Prod.fst
  else []

theorem hits (s : State n) (command : Fin n → Action n) :
    (accesses s command).length ≤ 3 := by
  rw [accesses]
  split
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
    have ht : ∀ a : Option (Fin n × Cell n), a.toList.length ≤ 1 := by
      rintro (_|x) <;> simp
    exact Nat.add_le_add_left (ht _) 2
  simp

theorem outside (s : State n) (command : Fin n → Action n) (i : Fin n)
    (hi : i ∉ accesses s command) : (transition s command).line i = s.line i := by
  unfold transition
  split
  · rename_i h
    simp only [accesses,dite_eq_left h] at hi
    dsimp only
    let a : Fin n := ⟨s.cursor,h⟩
    let j := (command a).follow (s.line a)
    cases he : ((command a).commit (s.line a) (s.line j)).2 with
    | none => rfl
    | some v =>
      obtain ⟨t,x⟩ := v
      rw [he] at hi
      exact Function.update_of_ne (show i ≠ t from fun hij => hi (by simp [hij])) _ _
  rfl

def small (s : State n) := s.cursor ≤ n ∧ s.dst ≤ n

variable (e : Pairing n k)

theorem bounded :
    (∀ t ≤ 2*k, small (tag^[t] (visit (raw e)))) ∧
    (∀ t ≤ n, small (fill^[t] (setup k (raw e)))) ∧
    (∀ t ≤ n, small ((reset k)^[t] (visit (completeTable k (raw e))))) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h := ht.trans (pairing_bound e)
    rw [tag_eq _ h]
    exact ⟨h,Nat.zero_le _⟩
  · intro t ht
    rw [fill_eq e ht,small,(state e t ht).index,(state e t ht).counter]
    exact ⟨ht,next_le _ _⟩
  intro t ht
  rw [restore ht]
  exact ⟨ht,Nat.zero_le _⟩

def traffic (z : State n) (act : State n → Fin n → Action n) (t : ℕ) :=
  ∑ j ∈ Finset.range t, let s := (fun s => transition s (act s))^[j] z
                       (accesses s (act s)).length

theorem traffic_le (z : State n) (act : State n → Fin n → Action n) (t : ℕ) :
    traffic z act t ≤ 3*t := by
  rw [traffic]
  exact (Finset.sum_le_sum (fun _ _ => hits _ _)).trans_eq (by simp [Nat.mul_comm])

def probes (k : ℕ) (x : Table n) :=
  traffic (visit x) (fun _ => paint) (2*k) +
  traffic (setup k x) (fun s => insert s.dst) n +
  traffic (visit (completeTable k x)) (fun _ => clean k) n

theorem probes_le : probes k (raw e) ≤ 9*n := by
  have hx := Nat.mul_le_mul_left 3 (pairing_bound e)
  apply (Nat.add_le_add (Nat.add_le_add (traffic_le ..) (traffic_le ..)) (traffic_le ..)).trans
  omega

def fromTable (y : Table n) (hy : y = completeTable k (raw e)) : LineOrder e where
  labels := ⟨fun i => (y i).2,by subst y; exact (supplied e).labels.injective⟩
  endpoints i := by subst y; exact (supplied e).endpoints i

theorem fromTable_eq (y : Table n) (hy : y = completeTable k (raw e)) :
    (fromTable e y hy).labels = order e := by subst y; exact supplied_eq e

end CoulombDynamics.Workspace.Borrow.Listing.InPlace
