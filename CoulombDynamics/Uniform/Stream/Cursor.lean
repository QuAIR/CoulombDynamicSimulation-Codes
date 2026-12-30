module

public import CoulombDynamics.Uniform.Stream.Walk

/-!
# An index-only depth-first cursor

The state is a path of local counters. An empty path marks termination.
A single counter controls the root, and appending a zero enters a child.
When the last frame returns the next sibling's index is incremented.
Only the indicated loop body is inspected at a dispatch. In particular
neither the list of children nor the expansion of a subtree is needed.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream.Cursor

variable {α : Type} {b d i j k l n : ℕ} {s t : Stream α} {x y z : List ℕ}
  {o : Option α} {p q : List α}

/-- Splice the updated child path back into its parent's path. -/
def up (i : ℕ) : List ℕ → List ℕ
  | [] => [i+1]
  | j::xs => i::j::xs

abbrev Reply (α : Type) := Option α × List ℕ

def call (i : ℕ) (g : List ℕ → Reply α) : List ℕ → Reply α
  | [] => (none,[i,0])
  | j::xs =>
    let a := g (j::xs)
    (a.1,up i a.2)

def step : Stream α → List ℕ → Reply α
  | _, [] => (none,[])
  | .leaf p, i::_ =>
    match p[i]? with
    | none => (none,[])
    | some a => (some a,[i+1])
  | .append s t, i::xs =>
    if i = 0 then call i (step s) xs
    else if i = 1 then call i (step t) xs
    else (none,[])
  | .loop n f, i::xs =>
    if hi : i < n then call i (step (f ⟨i,hi⟩)) xs else (none,[])

def Child (s : Stream α) (i : ℕ) (t : Stream α) :=
  ∀ xs, step s (i::xs) = call i (step t) xs

theorem left (s t : Stream α) : Child (s.append t) 0 s := by
  intro xs
  rw [step,ite_eq_left rfl]

theorem right (s t : Stream α) : Child (s.append t) 1 t := by
  intro xs
  rw [step,ite_eq_right (by decide),ite_eq_left rfl]

theorem get (f : Fin n → Stream α) (i : Fin n) : Child (loop n f) i.val (f i) := by
  intro xs
  rw [step,dite_eq_left i.isLt]

def Safe (b d : ℕ) (x : List ℕ) := x.length ≤ d ∧ ∀ i ∈ x, i ≤ b

theorem safe_nil : Safe b d [] := by simp [Safe]

theorem singleton (hi : i ≤ b) (hd : 0 < d) : Safe b d [i] := by simp [Safe,hi]; exact hd

theorem Safe.upward (h : Safe b d x) (hi : i < b) : Safe b (d+1) (up i x) := by
  rcases x with _|⟨j,x⟩
  · exact singleton hi (Nat.succ_pos _)
  exact ⟨Nat.succ_le_succ h.1,fun a ha =>
    (List.mem_cons.mp ha).elim (fun e => e ▸ hi.le) (h.2 a)⟩

/-- A path of actual dispatches, each annotated with its stack bound.
The output is a specification and is never part of the live cursor. -/
inductive Journey (s : Stream α) (b d : ℕ) :
    List ℕ → List ℕ → ℕ → List α → Prop
  | stop {x : List ℕ} (hs : Safe b d x) : Journey s b d x x 0 []
  | move {x : List ℕ} {o : Option α} {y z : List ℕ} {k : ℕ} {p : List α}
      (hx : x ≠ []) (hs : Safe b d x) (he : step s x = (o,y))
      (h : Journey s b d y z k p) : Journey s b d x z (k+1) (o.toList ++ p)

namespace Journey

theorem append (a : Journey s b d x y k p) (c : Journey s b d y z l q) :
    Journey s b d x z (k+l) (p++q) := by
  induction a with
  | stop => simpa using c
  | move hx hs he _ ih =>
    rw [List.append_assoc,Nat.succ_add]
    exact move hx hs he (ih c)

theorem single (hx : x ≠ []) (hs : Safe b d x) (he : step s x = (o,y))
    (ht : Safe b d y) : Journey s b d x y 1 o.toList := by
  simpa using move hx hs he (stop ht)

theorem lift (a : Journey t b d x y k p) (hc : Child s i t) (hi : i < b) :
    Journey s b (d+1) (up i x) (up i y) k p := by
  induction a with
  | stop h => exact stop (h.upward hi)
  | @move x o y z k p hx hs he _ ih =>
    cases x with
    | nil => exact False.elim (hx rfl)
    | cons j xs =>
      refine move (o:=o) (by simp [up]) (hs.upward hi) ?_ ih
      rw [up,hc,call,he]

theorem enter (a : Journey t b d [0] [] k p) (hc : Child s i t) (hi : i < b) :
    Journey s b (d+1) [i] [i+1] (k+1) p := by
  refine move (o:=none) (by simp) (singleton hi.le (Nat.succ_pos _)) ?_ (a.lift hc hi)
  rw [hc,call]
  rfl

end Journey
end CoulombDynamics.Uniform.Stream.Cursor
