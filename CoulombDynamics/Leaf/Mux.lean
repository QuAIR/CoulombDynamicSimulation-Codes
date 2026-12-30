module

public import CoulombDynamics.Leaf.Focus

/-!
# Selecting a vector by a partial address

A candidate row contributes only when its predicate is true.
If there is no match the result equals an explicit fallback
vector, including for empty collections of rows.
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

namespace Bus
variable {n : ℕ} {z : Fin n → X → Bits D} {P : Fin n → X → Prop}

def selectCost (n a b d : ℕ) :=
  (1+n*(a+4+3)+4) + (1+n*(a+b+3+4+3)+4) + d+2

def select (h : ∀ i, Flag E a (P i)) (g : ∀ i, Bus E b (z i))
    (k : Bus E d y) (he : ∀ s i, P i s → x s = z i s)
    (hk : ∀ s, (¬∃ i, P i s) → x s = y s) :
    Bus E (selectCost n a b d) x := by
  intro j
  have hh := Flag.some P h
  have hg := Flag.some (fun i s => P i s ∧ z i s j = 1) fun i => (h i).and (g i j)
  refine (Flag.choose hh hg (k j)).congr ?_
  intro s
  by_cases hm : ∃ i, P i s
  · rw [ite_eq_left hm]
    constructor
    · rintro ⟨i,hi,hz⟩
      rw [he _ _ hi]
      exact hz
    · intro hx
      obtain ⟨i,hi⟩ := hm
      rw [he _ _ hi] at hx
      exact ⟨i,hi,hx⟩
  · rw [ite_eq_right hm,hk _ hm]

end Bus
end Formula

open Formula
namespace Request
variable {X : Type*} {I : Type} {E : X → I → ℤ} {b d w q : ℕ}
  {r : X → Request w q} {W f : X → ℕ}

namespace Encoded

def activeCost (q b : ℕ) := testCost q b + (q+2 + selector q b+3)+3

def active (h : Encoded E b r W f) (j : ℕ) (hj : j < q+1) :
    Flag E (activeCost q b) (fun x => ∃ k, (r x).Picks (W x) j k) := by
  have hc := h.valid.and ((NatField.small E j hj.le).lt h.size)
  refine hc.congr ?_
  exact fun _ => ⟨fun ⟨u,v⟩ => ⟨_,Picks.of_valid u v⟩,fun ⟨_,g⟩ => ⟨g.valid,g.small⟩⟩

def hitCost (q b S : ℕ) := activeCost q b + (2*indexCost q b+2*(S+1)+5)+3

def hit (h : Encoded E b r W f) (j : ℕ) {k S : ℕ} (hk : k < S) :
    Flag E (hitCost q b S) (fun x => (r x).Picks (W x) j k) := by
  by_cases hj : j < q+1
  · have hc := (h.active j hj).and ((h.index hj).eq (NatField.small E k hk.le))
    refine hc.congr ?_
    exact fun _ => ⟨fun ⟨⟨_,ha⟩,he⟩ => ⟨ha.valid,ha.small,he⟩,
      fun ha => ⟨⟨_,ha⟩,ha.eq⟩⟩
  · refine ((Flag.literal E False).mono ?_).congr ?_
    · unfold hitCost; omega
    · exact fun x => iff_of_false id (fun ha => hj ha.pos)

end Encoded

end Request
end CoulombDynamics.Leaf
