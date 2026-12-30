module

public import CoulombDynamics.Workspace.Borrow.Enumeration
public import CoulombDynamics.Uniform.MachineCost

/-!
# Compiled input-address rotation

A single synchronous update gives both directions of the rotation.
Generating a gate uses only the forward address, followed by one
read from the externally supplied order for each data wire.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Listing.Turn

open CoulombDynamics.Uniform.Machine

inductive Reg
  | size | pairs | index
  deriving DecidableEq, Fintype

def input (n k i : ℕ) : Reg → ℕ
  | .size => n
  | .pairs => k
  | .index => i

def cut : Expr Reg := .binary .mul (.lit 2)
  (.binary .sub (.binary .div (.get .size) (.lit 2)) (.get .pairs))

def tail : Expr Reg := .binary .sub (.get .size) cut

def code : Reg → Expr Reg
  | .size => .get .size
  | .pairs => .select (.binary .lt (.get .index) tail)
      (.binary .add cut (.get .index)) (.binary .sub (.get .index) tail)
  | .index => .select (.binary .lt (.get .index) cut)
      (.binary .add (.get .index) tail) (.binary .sub (.get .index) cut)

variable {n k w : ℕ}

def output (n k i w : ℕ) := tick code (Uniform.Machine.width code w) (input n k i)

theorem compiled (hk : 2*k ≤ n) (hn : n ≤ 2^w) (i : Fin n) :
    output n k i.val w .index = (roll n k i).val ∧
    output n k i.val w .pairs = ((roll n k).symm i).val ∧
    instructions code 1 ≤ factor code ∧ storage code w ≤ factor code*(w+1) := by
  have hx (r : Reg) : input n k i.val r ≤ 2^w := by cases r <;> simp only [input] <;> omega
  rw [output,tick_eq code hx]
  refine ⟨?_,?_,by simpa using (costs code 1 w).1,(costs code 1 w).2⟩
  · by_cases h : i.val < 2*(n/2-k) <;> simp [step,code,Expr.eval,Op.eval,input,cut,tail,roll,h]
  by_cases h : i.val < n-2*(n/2-k) <;> simp [step,code,Expr.eval,Op.eval,input,cut,tail,roll,h]

def address (n k w : ℕ) (hk : 2*k ≤ n) (hn : n ≤ 2^w) (i : Fin n) : Fin n :=
  ⟨output n k i.val w .index, by rw [(compiled hk hn i).1]; exact Fin.isLt _⟩

theorem read_wire {A D : Type} (hk : 2*k ≤ n) (hn : n ≤ 2^w)
    (ord : Fin n ↪ Fin n) (i : Fin n) (x : D) :
    wire (A:=A) k ord (.inl (i,x)) = .inl (ord (address n k w hk hn i),x) := by
  have he : address n k w hk hn i = roll n k i := Fin.ext (compiled hk hn i).1
  rw [he]
  rfl

end CoulombDynamics.Workspace.Borrow.Listing.Turn
