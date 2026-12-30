module

public import CoulombDynamics.Partition.MacroSkeleton
public import CoulombDynamics.Partition.MacroTree

/-!
# Integer branch selectors for one physical partition node

The three physical calls use consecutive auxiliary intervals. The
offset to the next interval includes the current data reservation,
the loader temporary space and the cached recursive width.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution Macro Schedule ColorWord
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

variable {N Q P H S m g w : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w)

/-- The explicit zero-width stages correspond to the local preparation
and reflections. Retaining them makes the offsets definitionally equal
to those in the physical placement expression. -/
def selectNode (d warm S offset : ℕ) : Selector :=
  let x := nextF Q warm S
  let y := nextI Q warm S
  let f := C.widthAt d (warm-1) x
  let i := C.widthAt d (warm-1) y
  let u := smallLeaf Q S w m g (leaf H)
  let a := Address.extent (Keys N Q P S)
  let b := smallHead Q S w
  let v := Address.extent (Fin S × Dispatch.Output Q w)
  let r := Address.extent (Array x w m g)
  let s := Address.extent (Array y w m g)
  let h := smallLoad N Q P S x w m g
  let k := smallLoad N Q P S y w m g
  let z := offset + u + a + b
  let first := z + 0
  let fsize := (v+r) + (h+(f+0))
  let isize := (v+s) + (k+(i+0))
  let second := z + (0+fsize+0)
  let third := z + (0+fsize+0+isize+0)
  Selector.triple ⟨warm-1,x,first+v,first+(v+r)+h⟩
    ⟨warm-1,y,second+v,second+(v+s)+k⟩ ⟨warm-1,x,third+v,third+(v+r)+h⟩

def selector (d : ℕ) (j : Job) : Selector :=
  if 0 < j.slots ∧ j.slots ≤ 2*N then
    if j.warm = 0 ∧ j.slots < Q^3 then .segment
    else C.selectNode d j.warm j.slots j.scratch
  else .segment

theorem selector_eq (d : ℕ) (j : Job) :
    C.selector d j = Selector.shape (C.fixed d j) := by
  unfold selector fixed
  split
  · split
    · rfl
    rfl
  rfl

theorem selector_same (D : Driver leaf N Q P H m g w) : C.selector = D.selector := by
  have h : C.widthAt = D.widthAt := by
    funext d warm S
    rw [widthAt,widthAt,C.compactSpace_same D]
  funext d j
  unfold selector
  split
  · split
    · rfl
    unfold selectNode
    rw [h]
  rfl

theorem selector_count (d : ℕ) (j : Job) :
    (C.selector d j).count = 1 ∨ (C.selector d j).count = 37 := by
  unfold selector
  split
  · split
    · exact .inl rfl
    exact .inr rfl
  exact .inl rfl

theorem select_path (B d : ℕ) (t : Ticket) :
    Selector.path C.selector B d t = descendPath C.fixed B d t :=
  Selector.path_eq C.selector_eq B d t

end CoulombDynamics.Partition.Window.Driver
