module

public import CoulombDynamics.Leaf.BuildBracket
public import CoulombDynamics.Leaf.NatFormula

/-!
# Selecting one member of a finite family

A linear list of mutually exclusive guards evaluates one selected
walk. All other fragments act as identities. The cost is linear in
the number of selectable members and their common cost.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr CoulombDynamics.Leaf.Formula
namespace Walk

variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d j m q : ℕ}
  {U W : X → Walk m (Position q)} {A : X → Prop} {p : X → Polar} {v : X → ℝ}

namespace Builds

variable {f : X → ℕ} {l : ℕ}

def choose_le (F : ℕ → X → Walk m (Position q)) (hf : NatField E b f)
    (h : ∀ i, i < l → Builds E a d (F i)) (hj : j ≤ l) :
    Builds E a (j*(d+24*b+24*l+102))
      (fun x => if f x < j then F (f x) x else Walk.skip) := by
  induction j with
  | zero =>
    simp only [Nat.not_lt_zero,ite_false,zero_mul]
    exact skip E a
  | succ j ih =>
    have ht := hf.eq (NatField.small E j (Nat.le_of_succ_le hj))
    have hg := (h j hj).guard ht
    have hprev := ih (Nat.le_of_succ_le hj)
    refine ((hprev.follow hg).mono ?_).congr ?_
    · rw [Nat.succ_mul j]
      omega
    · intro x
      rcases lt_trichotomy (f x) j with hl|he|hg
      · simp [hl,hl.ne,hl.trans (Nat.lt_succ_self _)]
      · simp [he]
      · simp [not_lt.mpr hg.le,hg.ne',not_le.mpr hg]

def choose (F : ℕ → X → Walk m (Position q)) (hf : NatField E b f)
    (h : ∀ i, i < l → Builds E a d (F i)) (hj : ∀ x, f x < l) :
    Builds E a (l*(d+24*b+24*l+102)) (fun x => F (f x) x) := by
  refine (choose_le F hf h le_rfl).congr ?_
  exact fun x => ite_eq_left (hj x)

end Builds
end Walk

namespace Formula.Flag

variable {X : Type*} {I : Type} {E : X → I → ℤ} {n b : ℕ}

def literal (E : X → I → ℤ) (P : Prop) [Decidable P] : Flag E 1 (fun _ => P) := by
  if h : P then
    exact ⟨Condition.literal true,le_rfl,fun x => by simp [h]⟩
  else
    exact ⟨Condition.literal false,le_rfl,fun x => by simp [h]⟩

def all (P : ℕ → X → Prop) (h : ∀ i, i < n → Flag E b (P i)) :
    Flag E (1+n*(b+3)) (fun x => ∀ i, i < n → P i x) := by
  induction n with
  | zero => simpa using literal E True
  | succ n ih =>
    have hprev := ih fun i hi => h i (by omega)
    have hlast := h n (by omega)
    refine ((hprev.and hlast).mono ?_).congr ?_
    · rw [Nat.succ_mul]
      omega
    · intro x
      exact (Nat.forall_lt_succ_right).symm

def any (P : ℕ → X → Prop) (h : ∀ i, i < n → Flag E b (P i)) :
    Flag E (1+n*(b+4+3)+4) (fun x => ∃ i, i < n ∧ P i x) := by
  have h' := (all (fun i x => ¬P i x) (fun i hi => (h i hi).not)).not
  exact h'.congr (fun x => by push Not; rfl)

end Formula.Flag
end CoulombDynamics.Leaf
