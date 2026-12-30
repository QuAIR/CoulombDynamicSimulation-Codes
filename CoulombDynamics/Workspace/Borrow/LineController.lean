module

public import CoulombDynamics.Workspace.Borrow.LineFill

/-!
# In-place table controller and cleanup

One transition can read a cell at the cursor, read a second cell whose
index depends on the first result, and write one cell. The input table
is threaded unchanged except for the selected write. No auxiliary
table is available to any transition.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Listing.InPlace

open CoulombDynamics.FinalTime

variable {n k : ℕ}

structure Action (n : ℕ) where
  follow : Cell n → Fin n
  commit : Cell n → Cell n → ℕ × Option (Fin n × Cell n)

def transition (s : State n) (command : Fin n → Action n) : State n :=
  if h : s.cursor < n then
    let i : Fin n := ⟨s.cursor,h⟩
    let act := command i
    let a := s.line i
    let b := s.line (act.follow a)
    let c := act.commit a b
    ⟨s.cursor+1,c.1,match c.2 with
      | none => s.line
      | some (j,x) => Function.update s.line j x⟩
  else s

def paint (_ : Fin n) : Action n where
  follow a := a.2
  commit a b := (0,some (a.2,true,b.2))

def insert (d : ℕ) (i : Fin n) : Action n where
  follow _ := if h : d < n then ⟨d,h⟩ else i
  commit a b :=
    if a.1 then (d,none)
    else if h : d < n then (d+1,some (⟨d,h⟩,b.1,i)) else (d,none)

def clean (k : ℕ) (i : Fin n) : Action n where
  follow _ := i
  commit a _ := (0,some (i,false,if i.val < 2*k then a.2 else zero i))

def visit (x : Table n) := (⟨0,0,x⟩ : State n)

def tag (s : State n) := transition s paint
def fill (s : State n) := transition s (insert s.dst)
def reset (k : ℕ) (s : State n) := transition s (clean k)

theorem tag_eq (x : Table n) {t : ℕ} (ht : t ≤ n) :
    tag^[t] (visit x) = ⟨t,0,after x t⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih (by omega),after_step _ ⟨t,ht⟩]
    simp [tag,transition,paint,show t < n from ht]

theorem fill_step (s : State n) (h : s.cursor < n)
    (hf : (s.line ⟨s.cursor,h⟩).1 ≠ true → s.dst < n) : fill s = sweep s := by
  by_cases hi : (s.line ⟨s.cursor,h⟩).1 = true
  · simp [fill,transition,sweep,insert,h,hi]
  simp [fill,transition,sweep,insert,h,hi,hf hi]

variable (e : Pairing n k)

theorem fill_eq {t : ℕ} (ht : t ≤ n) :
    fill^[t] (setup k (raw e)) = sweep^[t] (setup k (raw e)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
    have hs := state e t (by omega)
    apply fill_step _ (by rw [hs.index]; exact ht)
    intro hi
    let i : Fin n := ⟨(sweep^[t] (setup k (raw e))).cursor,by rw [hs.index]; exact ht⟩
    have he := (mt (hs.flags i).mpr hi)
    have hh : next e t = ordinal e i := by
      rw [← hs.index,next_blank e i,← ordinal_off e he]
    exact (hs.counter.trans hh).trans_lt (ordinal_lt e i)

def completeTable (k : ℕ) (x : Table n) : Table n :=
  let y := tag^[2*k] (visit x)
  (fill^[n] ⟨0,2*k,y.line⟩).line

theorem computed : completeTable k (raw e) = filled k (raw e) := by
  rw [completeTable,tag_eq _ (pairing_bound e)]
  exact congrArg State.line (fill_eq e le_rfl)

theorem complete_value (i : Fin n) :
    (completeTable k (raw e) i).2 = order e i := by rw [computed,filled_eq]

def supplied : LineOrder e where
  labels := ⟨fun i => (completeTable k (raw e) i).2, by
    intro i j h
    exact (order e).injective (by simpa only [complete_value] using h)⟩
  endpoints i := by
    change (completeTable k (raw e) (front _ i)).2 = e i
    rw [complete_value]
    exact congrArg (fun x : Pairing n k => x i) (covers e)

theorem supplied_eq : (supplied e).labels = order e := Function.Embedding.ext (complete_value e)

def restored (k : ℕ) (x : Table n) := (reset k)^[n] (visit x)

theorem restore {t : ℕ} (ht : t ≤ n) (x : Table n) :
    (reset k)^[t] (visit x) =
      ⟨t,0,fun i => if i.val < t then (false,if i.val < 2*k then (x i).2 else zero i) else x i⟩ := by
  induction t with
  | zero => simp [visit]
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    simp only [reset,transition,clean,dite_eq_left (show t < n from ht),lt_self_iff_false,ite_false]
    congr 1
    funext i
    rw [Function.update_apply]
    by_cases hi : i.val = t
    · have he : i = (⟨t,ht⟩ : Fin n) := Fin.ext hi
      subst i
      simp
    have he : i ≠ (⟨t,ht⟩ : Fin n) := fun h => hi (congrArg Fin.val h)
    rw [ite_eq_right he]
    simp only [show i.val < t+1 ↔ i.val < t by omega]

theorem restored_eq : (restored k (completeTable k (raw e))).line = raw e := by
  rw [restored,restore le_rfl]
  funext i
  by_cases hi : i.val < 2*k
  · obtain ⟨x,rfl⟩ := prefix_slot (pairing_bound e) i hi
    have hh : order e (front (pairing_bound e) x) = e x :=
      congrArg (fun f : Pairing n k => f x) (covers e)
    simp [complete_value,hh,raw_front,hi]
  simp [raw,hi]

end CoulombDynamics.Workspace.Borrow.Listing.InPlace
