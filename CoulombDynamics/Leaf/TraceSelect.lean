module

public import CoulombDynamics.Leaf.Trace

/-!
# Tracing selections and completed copies

A padded selector rejects its incomplete last copy. The transfer
selector rewrites only the digit inside the original complete copy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open Slots

namespace Scaled.Trace

variable {ι α β : Type*} [DecidableEq ι] [Fintype α] [Fintype β]
  {s k n P : ℕ} {x y : ι} {a : ℝ} {X : Matrix ι ι ℂ} {p : Polar}
  {u v : α} {B : Scaled ι α a X}

theorem balanced (e : α ≃ Fin n) (hn : 0 < n) (h : n ≤ P)
    {i : Fin P} (hi : fresh n P i.val)
    (g : B.Trace s k (x,e.symm (digit hn i.val)) (y,v) p) :
    (B.balanced e hn h).Trace s k (x,i)
      (y,(repeated e hn h).pack (((repeated e hn h).read i).1,v))
      (p.times (gain P n / n)) := by
  constructor
  · rw [score_balanced,ite_eq_left hi]
    exact g.models.times _
  · rw [score_balanced,ite_eq_left hi,forward_balanced _ _ _ _ _ _ hi]
    dsimp only
    intro hh
    rw [g.forward (right_ne_zero_of_mul hh)]

theorem balanced_unused (B : Scaled ι α a X)
    (e : α ≃ Fin n) (hn : 0 < n) (h : n ≤ P) (x : ι)
    {i : Fin P} (hi : ¬fresh n P i.val) (y : ι × Fin P) :
    (B.balanced e hn h).Trace s k (x,i) y (Polar.scalar 0) :=
  rejected (by rw [score_balanced,ite_eq_right hi]) _

variable [Nonempty β] {Z : β → Matrix ι ι ℂ} {F : ∀ i, Scaled ι α a (Z i)}

theorem select {j : β} (h : (F j).Trace s k (x,u) (y,v) p) :
    (Scaled.select F).Trace s k (x,j,u) (y,j,v) (p.times (Fintype.card β)) := by
  constructor
  · rw [score_select,← Complex.ofReal_natCast]
    exact h.models.times _
  · rw [score_select]
    intro hh
    change (((F j).path.forward (x,u)).1,j,((F j).path.forward (x,u)).2) = _
    rw [h.forward (right_ne_zero_of_mul hh)]

variable [Nonempty α] [DecidableEq α]

theorem binary (e : β ≃ Fin n) (hn : 0 < n) (h : n ≤ P)
    {i : Fin P} (hi : fresh n P i.val)
    (g : (F (e.symm (digit hn i.val))).Trace s k (x,u) (y,v) p) :
    (Scaled.binarySelect F e hn h).Trace s k (x,i,u) (y,i,v) (p.times (gain P n)) := by
  constructor
  · rw [score_binary,ite_eq_left hi]
    exact g.models.times _
  · rw [score_binary,ite_eq_left hi,forward_binary _ _ _ _ _ _ _ hi]
    dsimp only
    intro hh
    rw [g.forward (right_ne_zero_of_mul hh)]

theorem binary_unused (F : ∀ i, Scaled ι α a (Z i))
    (e : β ≃ Fin n) (hn : 0 < n) (h : n ≤ P) (x : ι) (u : α)
    {i : Fin P} (hi : ¬fresh n P i.val) (y : ι × Fin P × α) :
    (Scaled.binarySelect F e hn h).Trace s k (x,i,u) y (Polar.scalar 0) :=
  rejected (by rw [score_binary,ite_eq_right hi]) _

end Scaled.Trace
end CoulombDynamics.Leaf
