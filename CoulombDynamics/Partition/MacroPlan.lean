module

public import CoulombDynamics.Partition.MacroLines
public import CoulombDynamics.Uniform.Stream.Packed

/-!
# One level of a partition-tree printer

Recursive calls are stored as four integers. Neither a recursive child
procedure nor a function producing children occurs in a call descriptor.
The packed program counter selects at most one recursive call per level.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Macro

open Execution CoulombDynamics.Uniform Stream.Cursor

structure Job where
  warm : ℕ
  slots : ℕ
  data : ℕ
  scratch : ℕ

inductive Plan where
  | block (x : Stream Line)
  | call (j : Job) (rev : Bool)
  | append (x y : Plan)

def direction (b : Bool) (s : Stream Line) : Stream Line :=
  if b then adj s else s

theorem direction_swap (b : Bool) (s : Stream Line) :
    direction (!b) s = adj (direction b s) := by
  cases b <;> simp [direction,twice_adj]

namespace Plan

/-- Expanding children is a semantic operation, absent from `fetch`. -/
def expand (r : Job → Stream Line) : Plan → Stream Line
  | .block x => x
  | .call j b => direction b (r j)
  | .append s t => (expand r s).append (expand r t)

def flip : Plan → Plan
  | .block x => .block (adj x)
  | .call j b => .call j (!b)
  | .append s t => .append t.flip s.flip

theorem expand_flip (r : Job → Stream Line) (a : Plan) :
    a.flip.expand r = adj (a.expand r) := by
  induction a with
  | block x => rfl
  | call j b => exact direction_swap b (r j)
  | append s t hs ht => rw [flip,expand,expand,hs,ht]; rfl

def orient (b : Bool) (a : Plan) : Plan := if b then a.flip else a

theorem expand_orient (r : Job → Stream Line) (a : Plan) (b : Bool) :
    (a.orient b).expand r = direction b (a.expand r) := by
  cases b <;> simp [orient,direction,expand_flip]

/-- Zero is the stop state. Descending a nonempty path uses a single
child and reconstructs the parental counter on the return path. -/
def fetch (B : ℕ) (recur : Job → Bool → ℕ → Dispatch Line) : Plan → ℕ → Dispatch Line
  | .block x, k => dispatch B x k
  | .call j b, k => recur j b k
  | .append s t, k =>
    if k = 0 then close else
    let i := k%B-1
    let j := k/B
    if i = 0 then descend B i j (fun _ => fetch B recur s j)
    else if i = 1 then descend B i j (fun _ => fetch B recur t j)
    else close

theorem fetch_eq (B : ℕ) (r : Job → Stream Line)
    (recur : Job → Bool → ℕ → Dispatch Line)
    (h : ∀ j b k, recur j b k = dispatch B (direction b (r j)) k)
    (a : Plan) (k : ℕ) : a.fetch B recur k = dispatch B (a.expand r) k := by
  induction a generalizing k with
  | block x => rfl
  | call j b => exact h j b k
  | append s t hs ht => simp only [fetch,expand,dispatch,hs,ht]

end Plan

/-- Reference expansion. The zero-depth program is empty. -/
def tree (layer : ℕ → Job → Plan) : ℕ → Job → Stream Line
  | 0, _ => .leaf []
  | d+1, j => (layer d j).expand (tree layer d)

/-- A single packed-cursor access. Its only recursive parameter is depth.
It reconstructs the selected path without building the expanded tree. -/
def single (layer : ℕ → Job → Plan) (B : ℕ) : ℕ → Job → Bool → ℕ → Dispatch Line
  | 0, _, _, k => dispatch B (.leaf []) k
  | d+1, j, b, k => ((layer d j).orient b).fetch B (single layer B d) k

theorem single_eq (layer : ℕ → Job → Plan) (B d : ℕ) (j : Job) (b : Bool) (k : ℕ) :
    single layer B d j b k = dispatch B (direction b (tree layer d j)) k := by
  induction d generalizing j b k with
  | zero => cases b <;> rfl
  | succ d ih => rw [single,Plan.fetch_eq B (tree layer d) _ ih,Plan.expand_orient,tree]

end CoulombDynamics.Partition.Macro
