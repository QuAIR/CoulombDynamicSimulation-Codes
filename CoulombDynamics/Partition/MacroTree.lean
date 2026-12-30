module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.MacroLocal
public import CoulombDynamics.Partition.CacheEngine
public import CoulombDynamics.Partition.CompactExtent

/-!
# Recursive printing of the physical tree

A frame queries the same bounded integer cache twice. Both forward
copies share the computed width. Only the selected child is visited
by a single access. The extent proof and the expanded reference tree
occur only in the correctness argument.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution Macro Schedule ColorWord CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {N Q P S R w H m g d warm : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w)

def widthAt (d warm S : ℕ) :=
  WidthCache.Generator.lookup C.compactSpace (extentDigits leaf H) H Q S d warm

def nodeFrame (d warm : ℕ) (hS : 0 < S) (hs : S ≤ 2*N) :
    Macro.Part (Array S w m g) :=
  letI : NeZero S := ⟨hS.ne'⟩
  let hw := (C.small hs).le
  let f := C.widthAt d (warm-1) (nextF Q warm S)
  let i := C.widthAt d (warm-1) (nextI Q warm S)
  let x := C.childFrame hw (nextF_le Q warm S) (warm-1) f
  let y := C.childFrame hw (nextI_le Q warm S) (warm-1) i
  (C.leaves hS hs).serial (C.wrapper hS x y)

/-- No recursive argument occurs in the local builder. -/
def fixed (d : ℕ) (j : Job) : Macro.Plan :=
  if h : 0 < j.slots ∧ j.slots ≤ 2*N then
    if j.warm = 0 ∧ j.slots < Q^3 then .block (.leaf [])
    else (C.nodeFrame d j.warm h.1 h.2).assemble
      (base (rowOrder j.slots w m g) j.data) j.scratch
  else .block (.leaf [])

/-- The executable interface at an arbitrary numerical position.
A step can begin in either direction, independently of the caller. -/
def access (B d : ℕ) (j : Job) (rev : Bool) (k : ℕ) :=
  Macro.single C.fixed B d j rev k

theorem node_links {F I : Schedule}
    {p : Procedure (Array (nextF Q warm S) w m g)}
    {q : Procedure (Array (nextI Q warm S) w m g)}
    {r : Job → Stream Line}
    (hS : 0 < S) (hs : S ≤ 2*N)
    (x : C.Bounds _ d F p) (y : C.Bounds _ d I q)
    (hx : Child r (warm-1) (nextF Q warm S) (C.widthAt d (warm-1) (nextF Q warm S))
      (rowOrder _ w m g) x.trace.code)
    (hy : Child r (warm-1) (nextI Q warm S) (C.widthAt d (warm-1) (nextI Q warm S))
      (rowOrder _ w m g) y.trace.code) :
    Links r (C.nodeFrame d warm hS hs) (C.combine hS hs x y).trace.code := by
  let : NeZero S := ⟨hS.ne'⟩
  let hw := (C.small hs).le
  let a := Dispatch.callVisit C.room hw (nextF_le Q warm S) C.modes C.grid x.trace
  let b := Dispatch.callVisit C.room hw (nextI_le Q warm S) C.modes C.grid y.trace
  have ha := C.childFrame_links hw (nextF_le Q warm S) x.trace hx
  have hb := C.childFrame_links hw (nextI_le Q warm S) y.trace hy
  exact (C.leaves_links r hS hs).serial (C.wrapper_links hS a b ha hb)

theorem width_eq (hd : d ≤ H) (warm : ℕ) (hS : 0 < S) (hs : S ≤ 2*N) :
    C.widthAt d warm S = Fintype.card (C.build d warm S hS hs).Aux := by
  have hw := hs.trans (C.room.log.trans (Nat.pow_le_pow_right (by decide) C.room.Qle))
  rw [widthAt,C.compactSpace_eq,WidthCache.Generator.lookup_eq _ _ C.room.Qle hw hd]
  exact C.extent_query hd warm hS hs

def Linked (S d warm : ℕ) (A : Schedule) (p : Procedure (Array S w m g)) : Prop :=
  ∃ x : C.Bounds S d A p, Child (Macro.tree C.fixed d) warm S (Fintype.card p.Aux)
    (rowOrder S w m g) x.trace.code

theorem tree_links (hd : d ≤ H) (warm : ℕ) (hS : 0 < S) (hs : S ≤ 2*N) :
    ∃ x : C.Bounds S d (Schedule.build Q d warm S) (C.build d warm S hS hs),
      Child (Macro.tree C.fixed d) warm S (C.widthAt d warm S)
        (rowOrder S w m g) x.trace.code := by
  induction d generalizing S warm with
  | zero =>
    rw [C.width_eq hd warm hS hs,Schedule.build,build]
    refine ⟨C.terminal 0 hS,?_⟩
    exact ⟨Address.number Empty,fun _ _ => rfl⟩
  | succ d ih =>
    rw [C.width_eq hd warm hS hs]
    change C.Linked S (d+1) warm (Schedule.build Q (d+1) warm S) (C.build (d+1) warm S hS hs)
    rw [Schedule.build,build]
    by_cases he : warm = 0 ∧ S < Q^3
    · simp only [ite_eq_left he]
      unfold Linked
      refine ⟨C.terminal (d+1) hS,Address.number Empty,fun a o => ?_⟩
      simp only [Macro.tree,fixed,dite_eq_left (And.intro hS hs),ite_eq_left he,Plan.expand]
      rfl
    simp only [ite_eq_right he]
    unfold Linked
    obtain ⟨x,hx⟩ := ih (Nat.le_of_succ_le hd) (warm-1) (nextF_pos C.order_pos warm hS)
      ((nextF_le Q warm S).trans hs)
    obtain ⟨y,hy⟩ := ih (Nat.le_of_succ_le hd) (warm-1) (nextI_pos C.order_pos warm hS)
      ((nextI_le Q warm S).trans hs)
    refine ⟨C.combine hS hs x y,?_⟩
    have h := C.node_links hS hs x y hx hy
    refine Child.from_part h h.need_eq.symm ?_
    intro a o
    simp only [Macro.tree,fixed,dite_eq_left (And.intro hS hs),ite_eq_right he]

end CoulombDynamics.Partition.Window.Driver
