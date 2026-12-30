module

public import CoulombDynamics.Uniform.Stream.Traversal

/-!
# A packed cursor with bounded dispatch cost

Zero terminates the stream. The low base-`B` digit, minus one, indexes
the current frame. Division by `B` gives the rest of the cursor. A loop
calls the indicated child factory only on a nonempty child path.

The counters below measure dispatches against the stream interface.
A probe asks for the indexed child. A scan pays for each inspected
position in a leaf. Costs internal to a child factory are separate.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream.Cursor

variable {α : Type} {B b d i r : ℕ} {s t : Stream α} {x : List ℕ}

def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::xs => i+1+B*pack B xs

theorem pack_lt (h : Safe b d x) (hb : b+1 < B) : pack B x < B^d := by
  induction x generalizing d with
  | nil => rw [pack]; exact pow_pos (by omega) _
  | cons i x ih =>
    obtain ⟨hd,hh⟩ := h
    rw [List.length_cons] at hd
    cases d with
    | zero => omega
    | succ d =>
      have hi := hh i (List.mem_cons_self ..)
      have hx := ih (d:=d) ⟨Nat.le_of_succ_le_succ hd,fun j hj => hh j (List.mem_cons_of_mem i hj)⟩
      rw [pack,pow_succ]
      nlinarith

theorem pack_nonzero (h : x ≠ []) : pack B x ≠ 0 := by
  cases x <;> simp [pack] at *

theorem digit (hi : i+1 < B) (x : List ℕ) :
    pack B (i::x) % B - 1 = i ∧ pack B (i::x) / B = pack B x := by
  rw [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hi]
  simp

structure Dispatch (α : Type) where
  out : Option α
  bank : ℕ
  nodes : ℕ
  probes : ℕ
  scans : ℕ

def close : Dispatch α := ⟨none,0,1,0,0⟩

/-- Single-pass fetch, tail recursive with an inspection counter. -/
def seek : List α → ℕ → ℕ → Option α × ℕ
  | [], _, a => (none,a)
  | x::_, 0, a => (some x,a+1)
  | _::xs, i+1, a => seek xs i (a+1)

theorem seek_eq (p : List α) (i a : ℕ) :
    (seek p i a).1 = p[i]? ∧ (seek p i a).2 ≤ p.length+a := by
  induction p generalizing i a with
  | nil => simp [seek]
  | cons x xs ih =>
    cases i with
    | zero => simp [seek]
    | succ i =>
      rw [seek,List.getElem?_cons_succ,List.length_cons]
      exact ⟨(ih i (a+1)).1,(ih i (a+1)).2.trans (by omega)⟩

def burst (p : List α) (i : ℕ) : Dispatch α :=
  let z := seek p i 0
  ⟨z.1,if z.1.isSome then i+2 else 0,1,0,z.2⟩

def back (B i : ℕ) (x : Dispatch α) : Dispatch α :=
  ⟨x.out,if x.bank = 0 then i+2 else i+1+B*x.bank,x.nodes+1,x.probes+1,x.scans⟩

def descend (B i j : ℕ) (resume : Unit → Dispatch α) : Dispatch α :=
  if j = 0 then ⟨none,i+1+B,1,0,0⟩ else back B i (resume ())

def dispatch (B : ℕ) : Stream α → ℕ → Dispatch α
  | .leaf p, x => if x = 0 then close else burst p (x%B-1)
  | .append s t, x =>
    if x = 0 then close else
    let i := x%B-1
    let j := x/B
    if i = 0 then descend B i j (fun _ => dispatch B s j)
    else if i = 1 then descend B i j (fun _ => dispatch B t j)
    else close
  | .loop n f, x =>
    if x = 0 then close else
    let i := x%B-1
    let j := x/B
    if h : i < n then descend B i j (fun _ => dispatch B (f ⟨i,h⟩) j)
    else close

def Agrees (B : ℕ) (a : Dispatch α) (u : Reply α) :=
  a.out = u.1 ∧ a.bank = pack B u.2

theorem agree_back {a : Dispatch α} {u : Reply α} (h : Agrees B a u) :
    Agrees B (back B i a) (u.1,up i u.2) := by
  obtain ⟨ho,hb⟩ := h
  refine ⟨ho,?_⟩
  change (if a.bank = 0 then i+2 else i+1+B*a.bank) = pack B (up i u.2)
  rw [hb]
  cases u.2 with
  | nil => simp [pack,up]
  | cons j xs =>
    rw [ite_eq_right (pack_nonzero (by simp)),up]
    rfl

theorem agree_child (i : ℕ) (h : Agrees B (dispatch B t (pack B x)) (step t x)) :
    Agrees B (descend B i (pack B x) (fun _ => dispatch B t (pack B x)))
      (call i (step t) x) := by
  cases x with
  | nil => simp [Agrees,descend,call,pack]
  | cons j xs =>
    rw [descend,ite_eq_right (pack_nonzero (by simp)),call]
    exact agree_back h

theorem agrees (s : Stream α) (h : ∀ i ∈ x, i ≤ b) (hb : b+1 < B) :
    Agrees B (dispatch B s (pack B x)) (step s x) := by
  induction s generalizing x with
  | leaf p =>
    cases x with
    | nil => simp [Agrees,dispatch,step,close,pack]
    | cons i xs =>
      have hi := h i (by simp)
      rw [dispatch,ite_eq_right (pack_nonzero (by simp)),(digit (by omega : i+1 < B) _).1,
        step,burst]
      simp only [(seek_eq p i 0).1]
      cases p[i]? <;> simp [Agrees,pack]
  | append s t hs ht =>
    cases x with
    | nil => simp [Agrees,dispatch,step,close,pack]
    | cons i xs =>
      have hi := h i (by simp)
      obtain ⟨hl,hr⟩ := digit (by omega : i+1 < B) xs
      have hx : ∀ j ∈ xs, j ≤ b := fun j hj => h j (List.mem_cons_of_mem i hj)
      simp only [dispatch,ite_eq_right (pack_nonzero (by simp) : pack B (i::xs) ≠ 0),hl,hr,step]
      split
      · exact agree_child i (hs hx)
      split
      · exact agree_child i (ht hx)
      exact ⟨rfl,rfl⟩
  | loop n f ih =>
    cases x with
    | nil => simp [Agrees,dispatch,step,close,pack]
    | cons i xs =>
      have hi := h i (by simp)
      obtain ⟨hl,hr⟩ := digit (by omega : i+1 < B) xs
      simp only [dispatch,ite_eq_right (pack_nonzero (by simp) : pack B (i::xs) ≠ 0),hl,hr,step]
      split
      · exact agree_child i (ih _ (fun j hj => h j (List.mem_cons_of_mem i hj)))
      exact ⟨rfl,rfl⟩

end CoulombDynamics.Uniform.Stream.Cursor
