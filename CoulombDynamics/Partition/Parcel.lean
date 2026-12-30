module

public import CoulombDynamics.Partition.SplitEquiv
public import CoulombDynamics.Partition.ReadHeader

/-!
# A movable record and a fixed metadata template

A parcel contains both physical positions and the original address. The
remaining header is synthesized from counters. For every unused position
the parcel is already exactly zero.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord Workspace
open scoped Classical
set_option synthInstance.maxSize 2048

abbrev Parcel (w m g : ℕ) := Fin w ⊕ Bool × (Position w ⊕ RecordWires m g)

variable {n m g N S w : ℕ} {J V σ : Type}

def parcel : Parcel w m g ↪ Row w m g where
  toFun
    | .inl i => .inl (.inr (.inr (.inr (4,i))))
    | .inr a => .inr a
  inj' := by rintro (i|a) (j|b) h <;> simp_all

def plain (w offset slots count den : ℕ) : Bits (Header w) :=
  header w 1 (if offset < count then 1 else 0) offset slots count den 0

def blank (w m g offset slots count den : ℕ) : Bits (Row w m g) :=
  Sum.elim (plain w offset slots count den) 0

theorem parcel_blank (offset slots count den : ℕ) :
    blank w m g offset slots count den ∘ parcel = 0 := by
  funext a
  rcases a with i|i
  · change digits w 0 i = 0
    rw [digits_zero]
    rfl
  rfl

set_option maxHeartbeats 20000 in
theorem vector_locked (a b c d e : ℕ) (k : Fin 5) (hk : k ≠ 4) :
    ![a,b,c,d,e] k = ![a,b,c,d,0] k := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  exact (hk rfl).elim

def headerMap (f : ℕ → Bits (Fin w)) (u : Bit) (offset slots count den addr : ℕ) : Bits (Header w) :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => u)
    (fun i => f (![offset, slots, count, den, addr] i.1) i.2)))

set_option maxHeartbeats 20000 in
theorem headerMap_same (f : ℕ → Bits (Fin w)) (u : Bit) (offset slots count den addr : ℕ) (i : Header w)
    (hi : ∀ b, i ≠ .inr (.inr (.inr (4,b)))) :
    headerMap f u offset slots count den addr i = headerMap f u offset slots count den 0 i := by
  rcases i with a|v|t|⟨k,b⟩ <;> simp only [headerMap,Sum.elim_inl,Sum.elim_inr]
  have hn : k ≠ 4 := by rintro rfl; exact hi b rfl
  exact congrArg (fun a => f a b) (vector_locked offset slots count den addr k hn)

set_option maxHeartbeats 20000 in
theorem header_same (u : Bit) (offset slots count den addr : ℕ) (i : Header w)
    (hi : (.inl i : Row w m g) ∉ Set.range parcel) :
    header w 1 u offset slots count den addr i = header w 1 u offset slots count den 0 i :=
  headerMap_same (digits w) u offset slots count den addr i (by
    intro b e
    exact hi ⟨.inl b,(congrArg Sum.inl e).symm⟩)

namespace Layout

variable (A : Layout N S J V) (D : System n m g N w σ V)

def outline (w : ℕ) (j : J) (q : Fin (A.len j)) :=
  plain w q.val (A.len j) (A.span j).count (A.span j).den

def template (w : ℕ) : Fin S → Bits (Header w) := A.cells.tabulate 0 (A.outline w)

def erase (w m g : ℕ) (j : J) (q : Fin (A.len j)) : Bits (Row w m g) :=
  Sum.elim (A.outline w j q) 0

def parcels (x : A.States D) (i : Fin S) : Bits (Parcel w m g) :=
  Function.curry (A.write D x) i ∘ parcel

theorem parcels_at (x : A.States D) (j : J) (q : Fin (A.len j)) :
    A.parcels D x (A.cells.atRow j q) = A.packet D j (x j) q ∘ parcel :=
  funext fun i => A.write_row D x j q (parcel i)

theorem parcels_gap (x : A.States D) {i : Fin S} (hi : A.cells.gap i) :
    A.parcels D x i = 0 :=
  funext fun a => A.cells.write_gap (fun j => A.packet D j (x j)) hi (parcel a)

theorem packet_outside (x : A.States D) (j : J) (q : Fin (A.len j)) (a : Row w m g)
    (h : a ∉ Set.range parcel) : A.packet D j (x j) q a = A.erase w m g j q a := by
  rcases a with i|i
  · have he := congrFun (A.packet_header D x j q) i
    exact he.trans (header_same _ _ _ _ _ _ _ h)
  exact False.elim (h ⟨.inr i,rfl⟩)

theorem parcels_empty (x : A.States D) (j : J) (q : Fin (A.len j))
    (h : ¬q.val < (A.span j).count) : A.parcels D x (A.cells.atRow j q) = 0 := by
  rw [A.parcels_at,packet,row,ite_eq_left q.isLt,dite_eq_right h]
  simpa only [blank,plain,ite_eq_right h] using
    (parcel_blank (w := w) (m := m) (g := g) q.val (A.len j) (A.span j).count (A.span j).den)

def body (x : A.States D) (j : J) (i : Fin (A.span j).count) : Bits (Parcel w m g) :=
  occupied D.pack D.decode (A.span j).e D.address D.src 1 (A.len j) (A.span j).den (x j) i ∘ parcel

theorem parcels_body (x : A.States D) (j : J) (i : Fin (A.span j).count) :
    A.parcels D x (A.cells.atRow j (Fin.castLE (A.fits j) i)) = A.body D x j i := by
  rw [A.parcels_at,packet]
  exact congrArg (· ∘ parcel) (row_occupied _ _ _ _ _ _ (A.fits j) _ _ i)

end Layout

end CoulombDynamics.Partition.Window
