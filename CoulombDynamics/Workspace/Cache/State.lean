module

public import CoulombDynamics.Workspace.Scan
public import CoulombDynamics.Workspace.ReadOnly

/-!
# A common scratch register for an ordered cache of table accesses
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Cache

open Execution Borrow Scan

open scoped Classical

variable {I D : Type} {w L : ℕ}

abbrev Work (w _L : ℕ) := Fin (w+1)
abbrev Slots (D : Type) (w L : ℕ) := (Fin L × Fin w) ⊕ (Fin L × D) ⊕ Work w L

/-- The address of each row is an arbitrary bit string. Invalid addresses
never select an input, including when the input table is empty. -/
def answer (e : I ↪ Word w) (f : I → Bits D) (b : Fin L → Word w) : Bits (Fin L × D) :=
  fun (i,d) => if g : b i ∈ Set.range e then f g.choose d else 0

def clear (e : I ↪ Word w) (x : Bits (I × D)) (b : Fin L → Word w) : Bits (I × D) :=
  fun (a,d) => if e a ∈ Set.range b then 0 else x (a,d)

def buffer (b : Fin L → Word w) (y : Bits (Fin L × D)) : Bits (Slots D w L) :=
  Sum.elim (Function.uncurry b) (Sum.elim y 0)

def fill (y : Bits (Fin L × D)) (s : List (Fin L)) : Bits (Fin L × D) :=
  fun (i,d) => if i ∈ s then y (i,d) else 0

def remove (e : I ↪ Word w) (x : Bits (I × D)) (b : Fin L → Word w) (s : List (Fin L)) :
    Bits (I × D) :=
  fun (a,d) => if ∃ i ∈ s, b i = e a then 0 else x (a,d)

@[simp] theorem fill_empty (y : Bits (Fin L × D)) : fill y [] = 0 := by
  funext i
  simp [fill]

@[simp] theorem remove_empty (e : I ↪ Word w) (x : Bits (I × D)) (b : Fin L → Word w) :
    remove e x b [] = x := by
  funext a
  simp [remove]

@[simp] theorem fill_end (y : Bits (Fin L × D)) : fill y (List.finRange L) = y := by
  funext i
  simp [fill]

@[simp] theorem remove_end (e : I ↪ Word w) (x : Bits (I × D)) (b : Fin L → Word w) :
    remove e x b (List.finRange L) = clear e x b := by
  funext a
  simp [remove,clear,Set.mem_range]

theorem answer_hit (e : I ↪ Word w) (f : I → Bits D) (b : Fin L → Word w)
    {i : Fin L} {a : I} (h : b i = e a) :
    row (answer e f b) i = f a := by
  have hx : b i ∈ Set.range e := ⟨a,h.symm⟩
  have he : hx.choose = a := e.injective (hx.choose_spec.trans h)
  funext d
  simp only [row,answer,dite_eq_left hx,he]

theorem answer_miss (e : I ↪ Word w) (f : I → Bits D) (b : Fin L → Word w)
    {i : Fin L} (h : b i ∉ Set.range e) :
    row (answer e f b) i = 0 := by
  funext d
  simp [row,answer,h]

theorem write_hit [DecidableEq I] (e : I ↪ Word w) (x : Bits (I × D)) (b : Fin L → Word w)
    (s : List (Fin L)) {i : Fin L} {a : I} (h : b i = e a) :
    write (remove e x b s) a 0 = remove e x b (i::s) := by
  funext z
  rcases z with ⟨j,d⟩
  by_cases hj : j = a
  · subst j
    simp [write,remove,h]
  simp [write,remove,h,Ne.symm hj,hj]

theorem remove_miss (e : I ↪ Word w) (x : Bits (I × D)) (b : Fin L → Word w)
    (s : List (Fin L)) {i : Fin L} (h : b i ∉ Set.range e) :
    remove e x b (i::s) = remove e x b s := by
  funext z
  have hj : b i ≠ e z.1 := fun hz => h ⟨_,hz.symm⟩
  simp [remove,hj]

theorem row_hit (e : I ↪ Word w) (x : Bits (I × D)) (b : Fin L → Word w)
    (h : ∀ i j a, b i = e a → b j = e a → i = j)
    {s : List (Fin L)} {i : Fin L} {a : I} (hi : i ∉ s) (ha : b i = e a) :
    row (remove e x b s) a = row x a := by
  have hn : ¬ ∃ j ∈ s, b j = e a := by
    rintro ⟨j,hj,he⟩
    exact hi ((h j i a he ha) ▸ hj)
  funext d
  simp only [row,remove,ite_eq_right hn]

end CoulombDynamics.Workspace.Cache
