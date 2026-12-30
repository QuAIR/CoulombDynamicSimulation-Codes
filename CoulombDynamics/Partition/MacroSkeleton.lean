module

public import CoulombDynamics.Partition.MacroStack

/-!
# Descent before any local instructions are requested

A selector is a finite tree of integer tuples and direction bits.
Ordinary segments have no payload at all. Consequently the descent
cannot inspect a local gate, a circuit list, a label, or a stream.
-/

@[expose] public section

namespace CoulombDynamics.Partition.Macro

inductive Selector where
  | segment
  | jump (j : Job) (rev : Bool)
  | fork (s t : Selector)

namespace Selector

def shape : Plan → Selector
  | .block _ => .segment
  | .call j b => .jump j b
  | .append p q => .fork (shape p) (shape q)

def flip : Selector → Selector
  | .segment => .segment
  | .jump j b => .jump j (!b)
  | .fork p q => .fork q.flip p.flip

def turn (s : Selector) (b : Bool) := if b then s.flip else s

def count : Selector → ℕ
  | .segment | .jump .. => 1
  | .fork p q => p.count + q.count + 1

def next (B : ℕ) : Selector → ℕ → Option Ticket
  | .segment, _ => none
  | .jump j b, k => some ⟨j,b,k⟩
  | .fork s t, k =>
    if k = 0 then none else
    let i := k%B-1
    let j := k/B
    if j = 0 then none
    else if i = 0 then next B s j
    else if i = 1 then next B t j
    else none

theorem shape_flip (p : Plan) : shape p.flip = (shape p).flip := by
  induction p with
  | block | call => rfl
  | append p q hp hq => rw [Plan.flip,shape,hq,hp,shape,flip]

theorem shape_turn (p : Plan) (b : Bool) : shape (p.orient b) = (shape p).turn b := by
  cases b
  · rfl
  exact shape_flip p

theorem shape_count (p : Plan) : (shape p).count = p.nodes := by
  induction p with
  | block | call => rfl
  | append p q hp hq => rw [shape,count,hp,hq,Plan.nodes]

theorem shape_next (p : Plan) (B k : ℕ) : (shape p).next B k = p.select B k := by
  induction p generalizing k with
  | block | call => rfl
  | append p q hp hq => simp only [shape,next,Plan.select,hp,hq]

def path (command : ℕ → Job → Selector) (B : ℕ) : ℕ → Ticket → List Frame
  | 0, _ => []
  | d+1, t =>
    ⟨d,t⟩ :: match ((command d t.job).turn t.rev).next B t.pc with
      | none => []
      | some w => path command B d w

theorem path_eq {cmd : ℕ → Job → Selector} {layer : ℕ → Job → Plan}
    (h : ∀ d j, cmd d j = shape (layer d j)) (B d : ℕ) (t : Ticket) :
    path cmd B d t = descendPath layer B d t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [path,descendPath,h,← shape_turn,shape_next]
    cases ((layer d t.job).orient t.rev).select B t.pc with
    | none => rfl
    | some t' => exact congrArg (List.cons _) (ih t')

/-- A call is surrounded by the loader, a local phase and the
inverse loader. Each of these is one segment at this granularity. -/
def invoke (j : Job) : Selector :=
  .fork (.fork .segment (.fork (.jump j false) .segment)) .segment

def triple (x y z : Job) : Selector :=
  let a := segment.fork (invoke x)
  let b := (a.fork segment).fork (invoke y).flip
  let c := (b.fork segment).fork (invoke z)
  let r := c.fork segment
  segment.fork ((segment.fork r).fork segment)

theorem triple_count (x y z : Job) : (triple x y z).count = 37 := by
  rfl

end Selector
end CoulombDynamics.Partition.Macro
