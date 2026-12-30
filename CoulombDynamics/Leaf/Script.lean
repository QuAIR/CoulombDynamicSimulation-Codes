module

public import CoulombDynamics.Leaf.LocalEvent

/-!
# Straight-line scripts with separately recorded factors

Static input registers are read-only. A step writes bounded mutable
registers and emits one polar factor. The factors are stored separately
and combined once after the loop, so large rational accumulators never
enter a collision formula.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Polar

theorem combine_assoc (a b c : Polar) :
    (a.combine b).combine c = a.combine (b.combine c) := by
  simp [combine,mul_assoc,add_assoc]

theorem combine_comm (a b : Polar) : a.combine b = b.combine a := by
  simp [combine,mul_comm,add_comm]

@[simp] theorem combine_one (a : Polar) : a.combine (scalar 1) = a := by simp [combine,scalar]
@[simp] theorem one_combine (a : Polar) : (scalar 1).combine a = a := by simp [combine,scalar]

end Polar

structure Update (I J : Type) where
  write : J → Expr (I ⊕ J)
  factor : PolarExpr (I ⊕ J)

abbrev Script (I J : Type) := List (Update I J)

namespace Update

open CoulombDynamics.Leaf.Expr
variable {I J : Type}

def next (σ : I → ℤ) (r : J → ℤ) (u : Update I J) :=
  transfer u.write (Sum.elim σ r)

def value (σ : I → ℤ) (r : J → ℤ) (u : Update I J) :=
  u.factor.read (Sum.elim σ r)

structure Bounded (u : Update I J) (t : ℕ) : Prop where
  write : ∀ i, (u.write i).weight ≤ t
  factor : u.factor.width ≤ t

theorem Bounded.mono {u : Update I J} {t t' : ℕ}
    (h : u.Bounded t) (ht : t ≤ t') : u.Bounded t' :=
  ⟨fun i => (h.write i).trans ht,h.factor.trans ht⟩

end Update

namespace Script

open CoulombDynamics.Leaf.Expr
variable {I J : Type}

inductive Run (k : ℕ) (σ : I → ℤ) :
    Script I J → (J → ℤ) → (J → ℤ) → Polar → Prop
  | nil {r} (hr : Small k r) : Run k σ [] r r (Polar.scalar 1)
  | cons {r t u c p} (hr : Small k r) (h : Run k σ c (Update.next σ r u) t p) :
      Run k σ (u::c) r t ((u.value σ r).combine p)

variable {c d : Script I J} {u : Update I J} {r t v : J → ℤ}
    {k n l b w : ℕ} {σ : I → ℤ} {p z : Polar}

namespace Run

theorem initial (h : Run k σ c r t p) : Small k r := by
  cases h <;> assumption

theorem final (h : Run k σ c r t p) : Small k t := by
  induction h <;> assumption

theorem one (hr : Small k r) (ht : Small k (u.next σ r)) :
    Run k σ [u] r (u.next σ r) (u.value σ r) := by
  simpa only [Polar.combine_one] using Run.cons (σ:=σ) (u:=u) hr (.nil ht)

theorem append (h : Run k σ c r t p) (g : Run k σ d t v z) :
    Run k σ (c++d) r v (p.combine z) := by
  induction h with
  | nil => simpa only [List.nil_append,Polar.one_combine] using g
  | cons hr _ ih =>
    rw [List.cons_append,Polar.combine_assoc]
    exact Run.cons hr (ih g)

end Run

structure Fits (c : Script I J) (n b : ℕ) : Prop where
  length : c.length ≤ n
  steps : ∀ u ∈ c, u.Bounded b

namespace Fits

theorem empty : Fits ([] : Script I J) 0 b :=
  ⟨le_rfl,by simp⟩

theorem one (h : u.Bounded b) : Fits [u] 1 b := ⟨le_rfl,by simpa using h⟩

theorem mono (h : Fits c n b) (hn : n ≤ l) (hb : b ≤ w) : Fits c l w :=
  ⟨h.length.trans hn,fun u hu => (h.steps u hu).mono hb⟩

theorem append (h : Fits c n b) (g : Fits d l b) : Fits (c++d) (n+l) b := by
  refine ⟨List.length_append.trans_le (Nat.add_le_add h.length g.length),?_⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (h.steps a) (g.steps a)

end Fits
end Script
end CoulombDynamics.Leaf
