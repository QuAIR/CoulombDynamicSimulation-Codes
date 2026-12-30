module

public import CoulombDynamics.Leaf.BinaryBus

/-!
# Signed fields and exact constants

A signed field is an integer expression with a certified
symbolic weight. Sign-magnitude words allow either encoding of
zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Expr
namespace Formula
variable {X : Type*} {I D J : Type} {E : X → I → ℤ} {a b d w : ℕ}
  {x y : X → Bits D} {f : X → ℕ} {u v : X → ℤ} {A : X → Prop}

def Integer (E : X → I → ℤ) (a : ℕ) (u : X → ℤ) :=
  { t : Expr I // t.weight ≤ a ∧ ∀ s, eval (E s) t = u s }

def NatField.int (h : NatField E a f) : Integer E a (fun s => (f s : ℤ)) :=
  let ⟨t,ht,h⟩ := h
  ⟨t.term,ht,fun s => (Natural.read _ _).trans (congrArg Nat.cast (h s))⟩

namespace Integer

def mono (h : Integer E a u) (he : a ≤ b) : Integer E b u :=
  let ⟨t,ht,h⟩ := h; ⟨t,ht.trans he,h⟩

def congr (h : Integer E a u) (he : ∀ s, u s = v s) : Integer E a v := funext he ▸ h

def literal (E : X → I → ℤ) (z : ℤ) (hz : z.natAbs ≤ 2^a) :
    Integer E (a+1) (fun _ => z) := by
  exact ⟨lit z,Nat.succ_le_succ
    ((Nat.log_mono_right hz).trans (le_of_eq (Nat.log_pow (by decide) _))),fun _ => rfl⟩

def read (E : X → I → ℤ) (i : I) : Integer E 1 (fun s => E s i) :=
  ⟨var i,le_rfl,fun _ => rfl⟩

def neg (h : Integer E a u) : Integer E (a+1) (fun s => -u s) :=
  let ⟨t,ht,h⟩ := h; ⟨-t,Nat.succ_le_succ ht,fun s => by rw [eval_neg,h]⟩

def add (h : Integer E a u) (g : Integer E b v) :
    Integer E (a+b+1) (fun s => u s+v s) :=
  let ⟨t,ht,h⟩ := h; let ⟨r,hr,g⟩ := g
  ⟨t+r,Nat.succ_le_succ (Nat.add_le_add ht hr),fun s => by rw [eval_add,h,g]⟩

def sub (h : Integer E a u) (g : Integer E b v) :
    Integer E (a+b+2) (fun s => u s-v s) := by
  refine ((h.add g.neg).mono ?_).congr (fun _ => (sub_eq_add_neg _ _).symm)
  omega

def choose (h : Flag E d A) (g : Integer E a u) (j : Integer E b v) :
    Integer E (d+a+b+2) (fun s => if A s then u s else v s) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,g⟩ := g
  obtain ⟨z,hz,j⟩ := j
  refine ⟨t.int r z,?_,fun s => by simp [h,g,j]⟩
  simp only [Condition.int,Expr.choose,weight_branch,weight_one]
  omega

def scalar (h : Integer E a u) : Scalar E (a+1) (fun s => (u s : ℝ)) :=
  let ⟨t,ht,h⟩ := h
  ⟨Fraction.integer t,by rw [Fraction.width_integer]; omega,fun s => by simp [h]⟩

def nat (h : Integer E a u) : NatField E (2*a+3) (fun s => (u s).toNat) := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨Natural.ofTerm t,by simp only [Natural.ofTerm,pos,weight_branch,Expr.weight_zero]; omega,
    fun s => by simp [h]⟩

end Integer

def Bus.signed {z : X → Bits (Signed w)} (h : Bus E a z) :
    Integer E (a+(wordCost w a+1)+wordCost w a+2) (fun s => signedValue (z s)) := by
  have hm : Bus E a (fun s => magnitude (z s)) := h.wire Sum.inr
  have hs : Flag E a (fun s => sign (z s) = 1) := h (.inl ())
  refine (Integer.choose hs hm.word.int.neg hm.word.int).congr ?_
  intro s
  by_cases hp : sign (z s) = 1 <;> simp [signedValue,polarity,hp]

end Formula
end CoulombDynamics.Leaf
