module

public import CoulombDynamics.Uniform.MachineCost
public import CoulombDynamics.Workspace.Routing.PortBounds
public import CoulombDynamics.Workspace.Routing.Cursor
public import CoulombDynamics.Workspace.Routing.Leaders

/-!
# Compiled controllers for routing addresses

Time is measured in stack instructions and memory in bits, including
both banks and evaluation scratch. The constant factors depend only on
the three fixed programs.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Routing

open CoulombDynamics.Uniform.Machine

variable {n k w j : ℕ}

namespace Port

def output (up s : Bool) (k j i : ℕ) : ℕ :=
  ((Uniform.Machine.tick code (Uniform.Machine.width code (2*k+4)))^[k+2] (start true up s k j i 0)) .base

theorem compiled (up s : Bool) (i : Index k) (j : Fin (sort k up).length) :
    output up s k j.val i.val = endpoint ((sort k up).get j) i s ∧
    instructions code (k+2) ≤ factor code * (k+2) ∧
    storage code (2*k+4) ≤ factor code * (2*k+5) := by
  obtain ⟨he,hb⟩ := port up s i j
  refine ⟨?_,costs code (k+2) (2*k+4)⟩
  rw [output,hb.execute le_rfl,he]

end Port

namespace Segment.Cursor

def output (n k j : ℕ) := (Uniform.Machine.tick code (Uniform.Machine.width code k))^[k] (input (full n) j)

theorem compiled (h : n ≤ 2^k) (hj : j < (nodes k (full n)).length) :
    output n k j .base = (nodes k (full n))[j].base ∧
    output n k j .width = (nodes k (full n))[j].width ∧
    instructions code k ≤ factor code * k ∧ storage code k ≤ factor code * (k+1) := by
  obtain ⟨ha,hb,hc⟩ := position h hj
  unfold output
  rw [hc.execute le_rfl]
  exact ⟨ha,hb,costs ..⟩

end Segment.Cursor

namespace Reflection

inductive Reg
  | size | pivot | index
  deriving DecidableEq, Fintype

abbrev Formula := Expr Reg

def input (n c j : ℕ) : Reg → ℕ
  | .size => n
  | .pivot => c
  | .index => j

def successor : Formula := .binary .add (.get .pivot) (.lit 1)

def half : Formula := .binary .div successor (.lit 2)

def small : Formula := .select (.binary .lt (.get .index) half) (.get .index)
    (.binary .add successor (.binary .sub (.get .index) half))

/-- The outputs are the total orbit count, the image and the smaller index. -/
def code : Reg → Formula
  | .size => .binary .add half (.binary .div
      (.binary .sub (.binary .sub (.get .size) (.lit 1)) (.get .pivot)) (.lit 2))
  | .pivot => .binary .mod (.binary .add (.binary .sub (.get .size) small) (.get .pivot))
      (.get .size)
  | .index => small

theorem small_eq (n c j : ℕ) : small.eval (input n c j) = leader c j := by
  by_cases h : j < (c+1)/2 <;> simp [Expr.eval,input,Op.eval,small,half,successor,leader,h]

theorem next (n c j : ℕ) :
    step code (input n c j) =
      input (pairCount n c) ((n-leader c j+c)%n) (leader c j) := by
  funext r
  cases r <;> simp [step,code,Expr.eval,Op.eval,input,half,successor,small_eq,pairCount]

def output (n c j w : ℕ) := Uniform.Machine.tick code (Uniform.Machine.width code w) (input n c j)

theorem compiled (h : n ≤ 2^w) (c : Fin n)
    (hj : j < (orbits (fun i => c-i)).length) :
    let x := output n c.val j w
    let i := (orbits (fun i => c-i))[j]
    x .size = (orbits (fun i => c-i)).length ∧
    x .index = i.val ∧ x .pivot = (c-i).val ∧
    instructions code 1 ≤ factor code ∧ storage code w ≤ factor code*(w+1) := by
  have hn : pairCount n c.val ≤ n := by unfold pairCount; omega
  have hj' : j < n := hj.trans_le ((reflection_length c).le.trans hn)
  have hx (r : Reg) : input n c.val j r ≤ 2^w := by cases r <;> simp only [input] <;> omega
  dsimp only
  rw [output,tick_eq code hx,next,Fin.val_sub,reflection_get]
  exact ⟨(reflection_length c).symm,rfl,rfl,by simpa using (costs code 1 w).1,(costs code 1 w).2⟩

end Reflection
end CoulombDynamics.Workspace.Routing
