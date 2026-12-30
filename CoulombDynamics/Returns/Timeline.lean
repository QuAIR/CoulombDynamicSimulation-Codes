module

public import CoulombDynamics.Returns.Probe
public import CoulombDynamics.Returns.Clocks

/-!
# One chronological word with marked cuts

A segment records a physical delay and a sublist of gates. Cutting up a
fixed word neither duplicates gates nor gives access to the input again.
The empty prefix at the time origin is included in the specification.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Matrix Fermion Execution

structure Segment (W : Type) where
  gap : ℝ
  gates : Program W

abbrev Timeline (W : Type) := List (Segment W)

variable {W : Type}

namespace Timeline

def gaps (l : Timeline W) : List ℝ := l.map Segment.gap

def word (l : Timeline W) : Program W := l.flatMap Segment.gates

def elapsed (l : Timeline W) : ℝ := (gaps l).sum

@[simp] theorem gaps_nil : gaps ([] : Timeline W) = [] := rfl

@[simp] theorem gaps_cons (z : Segment W) (l : Timeline W) :
    gaps (z :: l) = z.gap :: gaps l := rfl

@[simp] theorem word_nil : word ([] : Timeline W) = [] := rfl

@[simp] theorem word_cons (z : Segment W) (l : Timeline W) :
    word (z :: l) = z.gates ++ word l := rfl

@[simp] theorem elapsed_nil : elapsed ([] : Timeline W) = 0 := rfl

@[simp] theorem elapsed_cons (z : Segment W) (l : Timeline W) :
    elapsed (z :: l) = z.gap + elapsed l := by simp [elapsed]

@[simp] theorem gaps_append (l k : Timeline W) : gaps (l ++ k) = gaps l ++ gaps k :=
  List.map_append

@[simp] theorem word_append (l k : Timeline W) : word (l ++ k) = word l ++ word k :=
  List.flatMap_append

@[simp] theorem elapsed_append (l k : Timeline W) :
    elapsed (l ++ k) = elapsed l + elapsed k := by simp [elapsed]

@[simp] theorem length_gaps (l : Timeline W) : (gaps l).length = l.length := List.length_map _

theorem length_word (l : Timeline W) :
    (word l).length = (l.map fun z => z.gates.length).sum := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [ih]

/-- One predicate is evaluated at every cut, on successive prefixes. -/
def Along (F : ℝ → Program W → Prop) (t : ℝ) (p : Program W) (l : Timeline W) : Prop :=
  ∀ u v, l = u ++ v → F (t + elapsed u) (p ++ word u)

variable {F : ℝ → Program W → Prop} {l k : Timeline W} {t : ℝ} {p : Program W}

theorem Along.start (h : Along F t p l) : F t p := by
  simpa using h [] l rfl

theorem Along.finish (h : Along F t p l) : F (t + elapsed l) (p ++ word l) :=
  h l [] (List.append_nil l).symm

theorem Along.left (h : Along F t p (l ++ k)) : Along F t p l := by
  intro u v hu
  exact h u (v ++ k) (by rw [hu, List.append_assoc])

theorem Along.right (h : Along F t p (l ++ k)) :
    Along F (t + elapsed l) (p ++ word l) k := by
  intro u v hu
  simpa only [elapsed_append, word_append, add_assoc, List.append_assoc] using
    h (l ++ u) v (by rw [hu, List.append_assoc])

theorem Along.tail {z : Segment W} (h : Along F t p (z :: l)) :
    Along F (t + z.gap) (p ++ z.gates) l := by
  intro u v hu
  simpa only [elapsed_cons, word_cons, add_assoc, List.append_assoc] using
    h (z :: u) v (by rw [hu, List.cons_append])

@[simp] theorem along_nil : Along F t p [] ↔ F t p := by
  refine ⟨Along.start, ?_⟩
  intro h u v eq
  cases u with
  | nil => simpa
  | cons a u => simp at eq

@[simp] theorem along_cons {z : Segment W} :
    Along F t p (z :: l) ↔ F t p ∧ Along F (t + z.gap) (p ++ z.gates) l := by
  refine ⟨fun h => ⟨h.start, h.tail⟩, ?_⟩
  rintro ⟨h,h'⟩ u v eq
  cases u with
  | nil => simpa
  | cons a u =>
    obtain ⟨rfl,he⟩ := List.cons.inj eq
    simpa only [elapsed_cons, word_cons, add_assoc, List.append_assoc] using h' u v he

theorem Along.append (h : Along F t p l)
    (h' : Along F (t + elapsed l) (p ++ word l) k) : Along F t p (l ++ k) := by
  induction l generalizing p t with
  | nil => simpa using h'
  | cons z l ih =>
    rw [List.cons_append, along_cons]
    exact ⟨h.start, ih h.tail (by simpa only [elapsed_cons, word_cons, add_assoc,
      List.append_assoc] using h')⟩

theorem Along.imp {F' : ℝ → Program W → Prop} (h : Along F t p l)
    (hf : ∀ s q, F s q → F' s q) : Along F' t p l :=
  fun _ _ eq => hf _ _ (h _ _ eq)

theorem Along.interval (h : Along F t p l) (u v w : Timeline W) (eq : l = u ++ v ++ w) :
    F (t + u.elapsed) (p ++ u.word) ∧
    F (t + u.elapsed + v.elapsed) (p ++ u.word ++ v.word) := by
  rw [eq] at h
  exact ⟨h.left.right.start, h.left.right.finish⟩

end Timeline

variable {n m g : ℕ} {D : Type} [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]

def ReturnsAt (e : Model.Record m g ↪ Bits D) (b : Model.Picture) (P : Model.Parameters)
    (ε : ℝ) (l : Timeline (Wires n D W)) : Prop :=
  l.Along (fun t p => AtCut e p (Model.target b P t) ε) 0 []

def CleanReturns (e : Model.Record m g ↪ Bits D) (b : Model.Picture) (P : Model.Parameters)
    (ε : ℝ) (l : Timeline (Wires n D W)) : Prop :=
  l.Along (fun t p => Clean (initial n W e) Alternating p (Model.target b P t) ε) 0 []

theorem CleanReturns.reduced {e : Model.Record m g ↪ Bits D} {b : Model.Picture}
    {P : Model.Parameters} {ε : ℝ} {l : Timeline (Wires n D W)} (h : CleanReturns e b P ε l) :
    ReturnsAt e b P ε l :=
  Timeline.Along.imp h (fun t _ hc => AtCut.of_clean hc (Model.target_unitary b P t))

theorem CleanReturns.reference {e : Model.Record m g ↪ Bits D} {b : Model.Picture}
    {P : Model.Parameters} {ε : ℝ} {l : Timeline (Wires n D W)} (h : CleanReturns e b P ε l)
    {R : Type*} (ψ : R → Model.Config n m g → ℂ) (hψ : ∀ r, Alternating (ψ r))
    (hn : HasSum (fun r => mass (ψ r)) 1) (u v : Timeline (Wires n D W)) (eq : l = u ++ v) :
    (∑' r, mass (residual (initial n W e) u.word (Model.target b P u.elapsed) (ψ r))) ≤
      ε ^ 2 := by
  simpa using ((h u v eq).reference ψ hψ hn).2

end CoulombDynamics.Returns
