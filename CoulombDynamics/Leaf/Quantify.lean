module

public import CoulombDynamics.Leaf.BuildAverage

/-!
# Bounded quantifiers in static formulas

Static conjunctions and disjunctions are unrolled only to their
stated maximum. A variable bound enables a prefix.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr
namespace Formula.Flag
variable {X : Type*} {I : Type} {E : X → I → ℤ} {b d n : ℕ}

def every (P : Fin n → X → Prop) (h : ∀ i, Flag E b (P i)) :
    Flag E (1+n*(b+3)) (fun x => ∀ i, P i x) := by
  let Q (i : ℕ) (x : X) := if hi : i < n then P ⟨i,hi⟩ x else True
  have hc (i : ℕ) (hi : i < n) : Flag E b (Q i) := by simpa [Q,hi] using h ⟨i,hi⟩
  refine (all Q hc).congr ?_
  intro x
  constructor
  · exact fun g i => by simpa [Q,i.isLt] using g i.val i.isLt
  · exact fun g i hi => by simpa [Q,hi] using g ⟨i,hi⟩

def some (P : Fin n → X → Prop) (h : ∀ i, Flag E b (P i)) :
    Flag E (1+n*(b+4+3)+4) (fun x => ∃ i, P i x) := by
  have hc := (every (fun i x => ¬P i x) (fun i => (h i).not)).not
  exact hc.congr (fun x => by push Not; rfl)

def below {f : X → ℕ} (P : ℕ → X → Prop) (hf : NatField E d f)
    (hn : ∀ x, f x ≤ n) (h : ∀ i, i < n → Flag E b (P i)) :
    Flag E (1+n*(n+1+d+3+b+3+3)) (fun x => ∀ i, i < f x → P i x) := by
  have hc := all (n:=n) (fun i x => i < f x → P i x) fun i hi =>
    ((NatField.small E i hi.le).lt hf).imp (h i hi)
  refine hc.congr ?_
  intro x
  exact ⟨fun g i hi => g i (hi.trans_le (hn x)) hi,fun g i _ => g i⟩

end Formula.Flag
end CoulombDynamics.Leaf
