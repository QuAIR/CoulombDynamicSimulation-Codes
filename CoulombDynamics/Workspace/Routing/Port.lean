module

public import CoulombDynamics.Uniform.Machine
public import CoulombDynamics.Workspace.Routing.Wiring

/-!
# A fixed register machine for comparison endpoints

The machine visits a single branch of the bitonic network. One update
changes sorting mode to merging mode. All other nonterminal updates
discard a high bit of the comparison number. On termination only the
address register remains nonzero.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Routing.Port

open CoulombDynamics.Uniform.Machine

inductive Reg
  | mode | depth | span | dir | layer | row | side | base
  deriving Fintype, DecidableEq

abbrev State := Reg → ℕ
abbrev Formula := Expr Reg

def start (sorting up side : Bool) (k j i a : ℕ) : State
  | .mode => sorting.toNat
  | .depth => k
  | .span => 2^k
  | .dir => up.toNat
  | .layer => j
  | .row => i
  | .side => side.toNat
  | .base => a

def done (a : ℕ) : State
  | .base => a
  | _ => 0

def early : Formula :=
  .binary .div (.binary .mul (.get .depth) (.binary .add (.get .depth) (.lit 1))) (.lit 2)

def half : Formula := .binary .div (.get .span) (.lit 2)

def lower : Formula := .binary .lt (.get .row) half

def descend (sorting : Bool) : Reg → Formula
  | .depth => .binary .sub (.get .depth) (.lit 1)
  | .span => half
  | .dir => if sorting then lower else .get .dir
  | .layer => if sorting then .get .layer else .binary .sub (.get .layer) (.lit 1)
  | .row => .select lower (.get .row) (.binary .sub (.get .row) half)
  | .base => .select lower (.get .base) (.binary .add (.get .base) (.get .span))
  | r => .get r

def beginMerge : Reg → Formula
  | .mode => .lit 0
  | .layer => .binary .sub (.get .layer) early
  | r => .get r

def finish : Reg → Formula
  | .base => .binary .add (.get .base) (.binary .add
      (.select (.binary .eq (.get .dir) (.get .side)) (.get .span) (.lit 0))
      (.get .row))
  | _ => .lit 0

def code (r : Reg) : Formula :=
  .select (.get .mode)
    (.select (.binary .lt (.get .layer) early) (descend true r) (beginMerge r))
    (.select (.get .layer) (descend false r) (finish r))

variable {k i j : ℕ} (up s : Bool) (a : ℕ)

theorem terminal : step code (done a) = done a := by
  funext r
  cases r <;> simp [step,code,Expr.eval,done,finish,Op.eval]

theorem finish_step (k i : ℕ) :
    step code (start false up s k 0 i a) = done (a + initialWire k up i s) := by
  funext r
  cases r <;> simp [step,code,Expr.eval,start,done,finish,Op.eval,initialWire]
  cases up <;> cases s <;> simp

theorem merge_step_left (h : i < 2^k) (j : ℕ) :
    step code (start false up s (k+1) (j+1) i a) = start false up s k j i a := by
  funext r
  cases r <;> simp [step,code,Expr.eval,start,descend,half,lower,Op.eval,pow_succ,h]

theorem merge_step_right (h : 2^k ≤ i) (j : ℕ) :
    step code (start false up s (k+1) (j+1) i a) =
    start false up s k j (i-2^k) (a+2^(k+1)) := by
  funext r
  cases r <;> simp [step,code,Expr.eval,start,descend,half,lower,Op.eval,pow_succ,h.not_gt]

theorem enter_merge (h : k*(k+1)/2 ≤ j) (i : ℕ) :
    step code (start true up s k j i a) = start false up s k (j-k*(k+1)/2) i a := by
  funext r
  cases r <;> simp [step,code,Expr.eval,start,beginMerge,early,Op.eval,h.not_gt]

theorem sort_step_left (hj : j < layerCount k) (h : i < 2^k) :
    step code (start true up s (k+1) j i a) = start true true s k j i a := by
  unfold layerCount at hj
  funext r
  cases r <;> simp [step,code,Expr.eval,start,descend,half,lower,early,Op.eval,pow_succ,h,hj]

theorem sort_step_right (hj : j < layerCount k) (h : 2^k ≤ i) :
    step code (start true up s (k+1) j i a) =
    start true false s k j (i-2^k) (a+2^(k+1)) := by
  unfold layerCount at hj
  funext r
  cases r <;> simp [step,code,Expr.eval,start,descend,half,lower,early,Op.eval,pow_succ,h.not_gt,hj]

end CoulombDynamics.Workspace.Routing.Port
