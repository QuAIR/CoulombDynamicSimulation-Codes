module

public import CoulombDynamics.Uniform.Stream.PortRun
public import CoulombDynamics.Uniform.MachineCost

/-!
# A fixed integer program for forward and inverse cursor arithmetic
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Navigation

open Machine CoulombDynamics.Uniform.Stream CoulombDynamics.Uniform.Stream.Cursor

/-- The low digit indexes a leaf position or a child. One tick on
arrival supplies the quotient, digit and two possible continuations.
After a nested request a second tick incorporates the returned cursor.
The path stores only integers, independently of the token type. -/
inductive Reg
  | base | key | reply | index | tail | advance | enter | restore
  deriving DecidableEq, Fintype

def args (B x z : ℕ) : Reg → ℕ
  | .base => B
  | .key => x
  | .reply => z
  | _ => 0

def digit : Expr Reg := .binary .sub (.binary .mod (.get .key) (.get .base)) (.lit 1)

def increment : Expr Reg := .binary .add digit (.lit 2)

def child (q : Expr Reg) : Expr Reg :=
  .binary .add (.binary .add digit (.lit 1)) (.binary .mul (.get .base) q)

def program : Reg → Expr Reg
  | .index => digit
  | .tail => .binary .div (.get .key) (.get .base)
  | .advance => increment
  | .enter => child (.lit 1)
  | .restore => .select (.get .reply) (child (.get .reply)) increment
  | i => .get i

def bank (w B x z : ℕ) := tick program (width program w) (args B x z)

theorem outputs {B x z w : ℕ} (hB : B ≤ 2^w) (hx : x ≤ 2^w) (hz : z ≤ 2^w) :
    let i := x%B-1
    let y := bank w B x z
    y .index = i ∧ y .tail = x/B ∧ y .advance = i+2 ∧ y .enter = i+1+B ∧
      y .restore = if z = 0 then i+2 else i+1+B*z := by
  have h : ∀ j, args B x z j ≤ 2^w := by
    intro j
    cases j <;> simp [args,hB,hx,hz]
  intro i
  simp only [bank,tick_eq program h]
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  change i+1+B*1 = _
  rw [Nat.mul_one]

variable {α : Type}

structure Result (α : Type) where
  event : Dispatch α
  ticks : ℕ
  frames : ℕ

def halt : Result α := ⟨close,1,1⟩

def inspect (p : List α) (s : Reg → ℕ) : Result α :=
  let z := seek p (s .index) 0
  ⟨⟨z.1,if z.1.isSome then s .advance else 0,1,0,z.2⟩,1,1⟩

def nested (w B x : ℕ) (s : Reg → ℕ) (f : ℕ → Result α) : Result α :=
  if s .tail = 0 then ⟨⟨none,s .enter,1,0,0⟩,1,1⟩
  else
    let z := f (s .tail)
    let q := z.event
    let resume := bank w B x q.bank
    ⟨⟨q.out,resume .restore,q.nodes+1,q.probes+1,q.scans⟩,z.ticks+2,z.frames+1⟩

/-- Each frame has one indexed request at most. A leaf uses the
single sequential scan charged by the stream interface. -/
def visit (w B : ℕ) : Stream α → ℕ → Result α
  | .leaf p, x => if x = 0 then halt else inspect p (bank w B x 0)
  | .append s t, x =>
    if x = 0 then halt else
    let h := bank w B x 0
    if h .index = 0 then nested w B x h (fun y => visit w B s y)
    else if h .index = 1 then nested w B x h (fun y => visit w B t y)
    else halt
  | .loop n f, x =>
    if x = 0 then halt else
    let h := bank w B x 0
    if e : h .index < n then nested w B x h (fun y => visit w B (f ⟨h .index,e⟩) y)
    else halt

end CoulombDynamics.Uniform.Navigation
