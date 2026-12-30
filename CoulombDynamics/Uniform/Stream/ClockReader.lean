module

public import CoulombDynamics.Uniform.Stream.ClockDispatch
public import CoulombDynamics.Uniform.Stream.ClockPrefix

/-!
# A sequential reader for output times

Each request is a delay word and the stream of its laboratory circuit.
The reader calls its renderer on the current request, sends all events
of this one call and resumes on the next request. Only the integer
accumulator is retained across calls. A renderer never sees a prefix
or a suffix of the input.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Clock

open Execution Stream.Cursor

abbrev Request (W : Type) := ℕ × Stream (Gate W)

abbrev Renderer (W : Type) := (Reg → ℕ) → Stream (Gate W) → Stream (Gate W)

abbrev Event (W : Type) := Dispatch (Option (Gate W))

structure Reader (W : Type) where
  L : ℕ
  b : ℕ
  a : ℕ
  cap : ℕ
  rate : ℕ
  render : Renderer W

variable {W β : Type}

def delimit (s : Stream (Gate W)) : Stream (Option (Gate W)) :=
  .append (s.map some) (.leaf [none])

namespace Reader

variable (D : Reader W)

def reading (z : ℕ) (q : Request W) := run D.L D.b D.a z q.1

def row (z : ℕ) (q : Request W) := delimit (D.render (D.reading z q) q.2)

def consume (receive : β → Event W → β) (x : ℕ × β) (q : Request W) : ℕ × β :=
  let v := D.reading x.1 q
  (v .prev,(batch D.cap D.rate (delimit (D.render v q.2)) receive x.2).1)

def send (receive : β → Event W → β) (u : β) (l : List (Request W)) : β :=
  (l.foldl (D.consume receive) (0,u)).2

/-- Only used to state prefix invariants. -/
def carry (z : ℕ) (l : List (Request W)) :=
  l.foldl (fun x q => D.reading x q .prev) z

/-- Mathematical event log. The live reader never allocates this list. -/
def journal : ℕ → List (Request W) → List (Event W)
  | _, [] => []
  | z, q::l => events D.cap D.rate (D.row z q) ++ journal (D.reading z q .prev) l

theorem fold (receive : β → Event W → β) (u : β) (z : ℕ) (l : List (Request W)) :
    l.foldl (D.consume receive) (z,u) =
      (D.carry z l,(D.journal z l).foldl receive u) := by
  induction l generalizing z u with
  | nil => rfl
  | cons q l ih =>
    simp only [List.foldl_cons,consume,batch_eq,journal,List.foldl_append]
    exact ih _ _

theorem send_eq (receive : β → Event W → β) (u : β) (l : List (Request W)) :
    D.send receive u l = (D.journal 0 l).foldl receive u := by rw [send,D.fold]

theorem resume (receive : β → Event W → β) (u : β) (p l : List (Request W)) :
    D.send receive u (p++l) =
      (l.foldl (D.consume receive) (D.carry 0 p,D.send receive u p)).2 := by
  rw [send,List.foldl_append,D.fold receive u 0 p,D.send_eq]

def Ready (z : ℕ) (l : List (Request W)) (bits : ℕ) : Prop :=
  ∀ p q u, l = p ++ q::u →
    let x := D.carry z p
    let s := D.row x q
    x ≤ 2^clockWidth D.L D.b D.a ∧ q.1 ≤ 2^clockWidth D.L D.b D.a ∧
    D.reading x q .prev ≤ 2^clockWidth D.L D.b D.a ∧
    (∀ {β : Type} (receive : β → Event W → β) (v : β),
      (batch D.cap D.rate s receive v).2 = 0) ∧
    ∀ {β : Type} (receive : β → Event W → β) (v : β) (j : ℕ),
      (serve (Walk.radix D.cap D.rate) s receive j 1 v).2 < 2^bits

theorem ready_nil (z bits : ℕ) : D.Ready z [] bits := by
  intro p q u he
  simp at he

theorem ready_cons {z bits : ℕ} {q : Request W} {l : List (Request W)}
    (h : D.Ready (D.reading z q .prev) l bits)
    (hx : z ≤ 2^clockWidth D.L D.b D.a) (hy : q.1 ≤ 2^clockWidth D.L D.b D.a)
    (hz : D.reading z q .prev ≤ 2^clockWidth D.L D.b D.a)
    {k : ℕ} {out : List (Option (Gate W))} (hv : Checked D.cap D.rate k (D.row z q) out)
    (hb : Walk.cursorBits D.cap D.rate D.rate ≤ bits) : D.Ready z (q::l) bits := by
  intro p q' u he
  cases p with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact ⟨hx,hy,hz,hv.reset,fun receive v j =>
      (hv.bank receive v j).trans_le (Nat.pow_le_pow_right (by decide) hb)⟩
  | cons q'' p =>
    obtain ⟨rfl,hl⟩ := List.cons.inj he
    exact h p q' u hl

end Reader
end CoulombDynamics.Uniform.Clock
