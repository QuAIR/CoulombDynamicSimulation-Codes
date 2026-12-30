module

public import CoulombDynamics.Workspace.Borrow.Lookup
public import CoulombDynamics.Uniform.MachineCost

/-!
# Compiled binary search for the rejection cap

Each update tests a single candidate by integer arithmetic. In particular
the squared difference and the right hand side of the rejection test
are evaluated at the compiled intermediate precision.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Lookup.Cap

open CoulombDynamics.Uniform.Machine

inductive Reg
  | order | sites | colors | jump | answer
  deriving DecidableEq, Fintype

abbrev Formula := Expr Reg

def input (Q N b w a : ℕ) : Reg → ℕ
  | .order => Q
  | .sites => N
  | .colors => b
  | .jump => 2^w
  | .answer => a

def half : Formula := .binary .div (.get .jump) (.lit 2)

def trial : Formula := .binary .add (.get .answer) half

def scaled : Formula := .binary .mul trial (.get .colors)

def excess : Formula := .binary .sub scaled (.get .sites)

def limit : Formula := .binary .mul
  (.binary .mul (.binary .mul (.lit 64) (.get .order)) (.get .sites)) (.get .colors)

def code : Reg → Formula
  | .jump => half
  | .answer =>
    .select (.binary .lt (.get .sites) trial) (.get .answer)
      (.select (.binary .lt (.get .sites) scaled)
        (.select (.binary .lt limit (.binary .mul excess excess)) (.get .answer) trial) trial)
  | r => .get r

variable {Q N b w t a : ℕ}

theorem next (Q N b t a : ℕ) :
    step code (input Q N b (t+1) a) = input Q N b t
      (if allowed Q N b (a+2^t) then a+2^t else a) := by
  funext i
  cases i <;> simp [step,code,Expr.eval,Op.eval,input,trial,half,scaled,limit,excess,
    pow_succ,allowed]
  split_ifs <;> simp_all
  omega

theorem run (Q N b t a : ℕ) :
    (step code)^[t] (input Q N b t a) =
      input Q N b 0 (search (allowed Q N b) t a) := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply,next,ih,search]

theorem bounded (hQ : Q ≤ 2^w) (hN : N ≤ 2^w) (hb : b ≤ 2^w) (ha : a + 2^t ≤ 2^w) :
    Bounded code (input Q N b t a) t w := by
  induction t generalizing a with
  | zero =>
    intro j hj i
    have : j = 0 := by omega
    subst j
    cases i <;> simp only [Function.iterate_zero_apply,input] <;> omega
  | succ t ih =>
    rintro (_|j) hj i
    · have ha₁ := (Nat.le_add_right _ _).trans ha
      have ha₂ := (Nat.le_add_left _ _).trans ha
      cases i <;> simp only [Function.iterate_zero_apply,input] <;> assumption
    rw [Function.iterate_succ_apply,next]
    apply ih _ j (by omega) i
    rw [pow_succ] at ha
    split <;> omega

def output (Q N b w : ℕ) :=
  ((tick code (Uniform.Machine.width code w))^[w] (input Q N b w 0)) .answer

theorem compiled [NeZero b] (hQ : Q ≤ 2^w) (hN : N < 2^w) (hb : b ≤ 2^w) :
    output Q N b w = threshold Q N b ∧
    instructions code w ≤ factor code * w ∧ storage code w ≤ factor code * (w+1) := by
  have h := bounded (t:=w) (a:=0) hQ hN.le hb (by simp)
  refine ⟨?_,costs ..⟩
  rw [output,h.execute le_rfl,run,cap hN]
  rfl

end CoulombDynamics.Workspace.Borrow.Lookup.Cap
