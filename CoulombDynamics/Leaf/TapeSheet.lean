module

public import CoulombDynamics.Leaf.StackBuild

/-!
# Finite tables of bounded expression tapes

Table lookup is charged even with a linear scan for each requested
field. Replaying a table yields exactly the networks built directly
from its expressions. Only the stored rows are read by the replay.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Expr

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Workspace

structure Sheet (n m k : ℕ) where
  rows : List (TapeCode n k)
  count : rows.length = m

namespace Sheet

variable {n m k : ℕ}

def tabulate (f : Fin m → TapeCode n k) : Sheet n m k := ⟨List.ofFn f,List.length_ofFn⟩

def get (s : Sheet n m k) (i : Fin m) : TapeCode n k :=
  s.rows.get (Fin.cast s.count.symm i)

@[simp] theorem get_tabulate (f : Fin m → TapeCode n k) (i : Fin m) :
    (tabulate f).get i = f i := by
  simp [get,tabulate,List.get_eq_getElem]
  exact congrArg f (Fin.ext rfl)

def cells (s : Sheet n m k) := ∑ i, (1+(s.get i).code.length)

theorem cells_le (s : Sheet n m k) : s.cells ≤ m*(1+k) := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Nat.add_le_add_left (s.get i).length 1)).trans ?_
  simp

variable {I J D : Type} [Fintype I] [Address I] [Fintype J] [Address J]
  {w t : ℕ}

def pack (f : J → Expr I) (h : ∀ j, (f j).weight ≤ k) :
    Sheet (Fintype.card I) (Fintype.card J) k :=
  tabulate fun j => TapeCode.pack (f ((Address.number J).symm j)) (h _)

def field (J : Type) [Fintype J] [Address J] (s : Sheet n (Fintype.card J) k) (j : J) :=
  s.get (Address.number J j)

@[simp] theorem field_pack (f : J → Expr I) (h : ∀ j, (f j).weight ≤ k) (j : J) :
    field J (pack f h) j = TapeCode.pack (f j) (h j) := by
  rw [field,pack,get_tabulate]
  exact congrArg (fun i => TapeCode.pack (f i) (h i)) ((Address.number J).symm_apply_apply j)

def read (I J : Type) [Fintype I] [Address I] [Fintype J] [Address J]
    (s : Sheet (Fintype.card I) (Fintype.card J) k) (j : J) :=
  TapeCode.read I (field J s j)

@[simp] theorem read_pack (f : J → Expr I) (h : ∀ j, (f j).weight ≤ k) :
    read I J (pack f h) = f := by
  funext j
  simp [read]

variable [Fintype D] [DecidableEq D] (v : I → Network D (Arithmetic.Z w))

def replay (J : Type) [Fintype J] [Address J]
    (s : Sheet (Fintype.card I) (Fintype.card J) k) (j : J) :=
  TapeCode.replay v (field J s j)

@[simp] theorem replay_pack (f : J → Expr I) (h : ∀ j, (f j).weight ≤ k) :
    replay v J (pack f h) = fun j => (f j).build v := by
  funext j
  simp [replay]

def work (s : Sheet (Fintype.card I) m k) :=
  ∑ i : Fin m, let c := TapeCode.unpack I (s.get i); 1 + (i.val+1) + c.length * Fintype.card I + Expr.work v c

def workBound (n m k w t : ℕ) := m*(1+m+k*n+Expr.workBound w t k)

theorem work_le (ht : ∀ i, (v i).size ≤ t) (s : Sheet (Fintype.card I) m k) :
    work v s ≤ workBound (Fintype.card I) m k w t := by
  refine le_trans (b:=∑ _i : Fin m, (1+m+k*Fintype.card I+Expr.workBound w t k)) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    have hl : (TapeCode.unpack I (s.get i)).length ≤ k := by
      rw [TapeCode.unpack,List.length_map]
      exact (s.get i).length
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left i.isLt 1)
      (Nat.mul_le_mul_right _ hl)) ((s.get i).bounds v ht).1
  · simp [workBound]

end Sheet
end CoulombDynamics.Leaf.Expr
