module

public import CoulombDynamics.Workspace.Borrow.Overlay

/-!
# Streaming source preprocessing without a second source array

The cursor is a single index. Each update reads the current cell and
its predecessor, then replaces just the current cell. The same
`Q+1` bits per original source slot suffice at every intermediate step.
The lookup uses recovered differences even for the final range check.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay

open Model Execution CoulombDynamics.Partition
open CoulombDynamics.Frame (ScalarSample)
open CoulombDynamics.Uniform.Machine

variable {s w n b Q : ℕ} {p : Parameters} {T : ℝ} {d : Fin s → ℕ} {x : Bank s}

def scan (w : ℕ) (q : ℕ × Bank s) := (q.1+1,write w q.2 q.1)

theorem scan_eq (w : ℕ) (x : Bank s) (k : ℕ) :
    (scan w)^[k] (0,x) = (k,after w x k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem scan_local (w : ℕ) (x : Bank s) (k : ℕ) (i : Fin s) (hi : i.val ≠ k) :
    ((scan w)^[k+1] (0,x)).2 i = ((scan w)^[k] (0,x)).2 i := by
  rw [scan_eq,scan_eq]
  change after w x (k+1) i = after w x k i
  rw [after,write]
  split
  · rename_i hk
    exact Function.update_of_ne (show i ≠ ⟨k,hk⟩ from fun h => hi (congrArg Fin.val h)) _ _
  rfl

theorem scan_bound (hx : ∀ i, d i = x i+1) (hd : (∑ i, d i) ≤ 2^w) (hs : s ≤ 2^w)
    (k : ℕ) (hk : k ≤ s) :
    ((scan w)^[k] (0,x)).1 ≤ 2^w ∧ ∀ i, ((scan w)^[k] (0,x)).2 i ≤ 2^w := by
  rw [scan_eq]
  refine ⟨hk.trans hs,?_⟩
  intro i
  have h := phase hx hd hk
  change after w x k i ≤ _
  by_cases hi : i.val < k
  · rw [h.written _ hi]
    exact (offset_column d).limit hd _ i.isLt
  rw [h.unread _ (Nat.le_of_not_gt hi)]
  have hu := Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [hx] at hu
  omega

/-- The only mutable array returned by the preprocessing pass. -/
def finishBank (w : ℕ) (x : Bank s) := ((scan w)^[s] (0,x)).2

theorem indexed (hx : ∀ i, d i = x i+1) (hd : (∑ i, d i) ≤ 2^w) :
    Column d (column (finishBank w x)) ∧ ∀ i, lookup w (finishBank w x) i = x i := by
  rw [finishBank,scan_eq]
  exact ⟨built hx hd,preserved hx hd⟩

def decoded (w : ℕ) (y : Bank s) (hd : ∀ i, d i = lookup w y i+1) :
    Option (ℕ × ℕ) → Option (Σ i, Fin (d i))
  | none => none
  | some (i,j) =>
    if hi : i < s then
      if hj : j < lookup w y ⟨i,hi⟩ + 1 then
        some ⟨⟨i,hi⟩,⟨j,by rwa [hd]⟩⟩
      else none
    else none

theorem decoded_eq (y : Bank s) (hd : ∀ i, d i = lookup w y i+1) :
    decoded w y hd = restore d := by
  funext a
  rcases a with _|⟨i,j⟩
  · rfl
  rw [decoded,restore]
  split
  · rename_i hi
    by_cases hj : j < d ⟨i,hi⟩
    · rw [dite_eq_left hj,dite_eq_left (by rwa [← hd])]
    rw [dite_eq_right hj,dite_eq_right (by rwa [← hd])]
  rfl

variable (r : ScalarSample p T b)

def raw : Bank p.sources := fun i => (r.coarse.code i).toNat

def slots (Q : ℕ) := finishBank Q (raw r)

theorem values (h : 2*r.records n ≤ 2^Q) (i : Fin p.sources) :
    lookup Q (slots r Q) i = raw r i :=
  (indexed (x:=raw r) (fun _ => rfl) (sizes r h).2.2).2 i

theorem charge_code (h : 2*r.records n ≤ 2^Q) (i : Fin p.sources) :
    (lookup Q (slots r Q) i : ℤ) = r.coarse.code i := by
  have h' : (-1 : ℝ) < (r.coarse.code i : ℝ) := by
    linarith [(abs_le.mp (r.coarse.close i)).2,p.charge_pos i]
  have hz : (-1 : ℤ) < r.coarse.code i := by exact_mod_cast h'
  rw [values r h]
  exact Int.toNat_of_nonneg (by omega)

def localSource (Q : ℕ) (y : Bank p.sources)
    (hy : ∀ i, r.coarse.copies i = lookup Q y i+1)
    (j : Fin (Fintype.card r.Replica)) :=
  decoded Q y hy (output p.sources Q (column y) j.val)

theorem count_eq (h : 2*r.records n ≤ 2^Q) (i : Fin p.sources) :
    r.coarse.copies i = lookup Q (slots r Q) i + 1 := by rw [values r h]; rfl

theorem generated_in_place (h : 2*r.records n ≤ 2^Q)
    (src : r.Replica → Bits (Window.Position w)) (a : ℕ) :
    original (consecutive n r.Replica) src (catalog n (Uniform.replicaOrder r)) a =
      row n (localSource r Q (slots r Q) (count_eq r h)) src a := by
  have hc : Column r.coarse.copies (column (slots r Q)) :=
    (indexed (x:=raw r) (fun _ => rfl) (sizes r h).2.2).1
  rw [show localSource r Q (slots r Q) (count_eq r h) =
      source r (column (slots r Q)) Q by
    funext j
    rw [localSource,decoded_eq]
    rfl]
  exact (generated r h hc src a).1

def setupTime (s : ℕ) := instructions combine s + 4*s

def setupStorage (w : ℕ) := storage combine w + 3*(w+1)

def accessTime (w : ℕ) := time w + instructions recover 1 + 3

def accessStorage (w : ℕ) := space w + storage recover w + 3*(w+1)

theorem costs_in_place (s w : ℕ) :
    setupTime s ≤ (factor combine+4)*s ∧
    setupStorage w ≤ (factor combine+3)*(w+1) ∧
    accessTime w ≤ (constant+factor recover+3)*(w+1) ∧
    accessStorage w ≤ (constant+factor recover+3)*(w+1) := by
  obtain ⟨hc,sc⟩ := costs combine s w
  obtain ⟨hr,sr⟩ := costs recover 1 w
  obtain ⟨ht,st⟩ := price w
  have he := hr.trans (Nat.mul_le_mul_left (factor recover) (show 1 ≤ w+1 by omega))
  simp only [setupTime,setupStorage,accessTime,accessStorage,Nat.add_mul]
  omega

end CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay
