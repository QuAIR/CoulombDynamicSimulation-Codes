module

public import CoulombDynamics.Leaf.GuardMove

/-!
# Forward evaluations with a contracted score

A trace records the exact destination whenever its score is nonzero.
The polar value is allowed one downward reciprocal approximation per
physical collision. Rejected traces need no specified destination.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

namespace Polar

def times (p : Polar) (t : ℝ) := (scalar t).combine p

@[simp] theorem value_times (p : Polar) (t : ℝ) : (p.times t).value = (t:ℂ)*p.value := by
  simp [times]

variable {s k : ℕ} {x : ℂ} {p : Polar}

theorem Models.times (h : p.Models s k x) (t : ℝ) : (p.times t).Models s k ((t:ℂ)*x) := by
  change ((Polar.scalar t).combine p).Models s k _
  simpa only [Nat.zero_add] using (Models.of_eq (s:=s) (k:=0) (value_scalar t)).combine h

theorem Models.multiply (h : p.Models s k x) (u : Polar) :
    (u.combine p).Models s k (u.value*x) := by
  simpa using (Models.of_eq (s:=s) (k:=0) (a:=u) rfl).combine h

theorem Models.zero_iff (p : Polar) : p.Models s k 0 ↔ p.scale = 0 := by
  refine ⟨Models.zero, fun h => Models.of_eq ?_⟩
  simp [value,h]

end Polar

namespace Scaled

variable {ι α β : Type*} [DecidableEq ι] [Fintype α] [Fintype β]
  {X Y : Matrix ι ι ℂ} {a b : ℝ}

structure Trace (B : Scaled ι α a X) (s k : ℕ) (x y : ι × α) (p : Polar) : Prop where
  models : p.Models s k (B.score x)
  forward : B.score x ≠ 0 → B.path.forward x = y

namespace Trace

variable {s k l : ℕ} {x y : ι × α} {p : Polar} {B : Scaled ι α a X}

theorem rejected (hz : B.score x = 0) (y : ι × α) : B.Trace s k x y (Polar.scalar 0) :=
  ⟨Polar.Models.of_eq (by simp [hz]),fun h => False.elim (h hz)⟩

theorem zero (a : ℝ) (x y : ι × α) :
    (Scaled.zero ι α a).Trace s k x y (Polar.scalar 0) := rejected (score_zero _ _) _

theorem mono (h : B.Trace s k x y p) (hk : k ≤ l) :
    B.Trace s l x y p := ⟨h.models.mono hk,h.forward⟩

theorem cast (h : B.Trace s k x y p) (ha : a = b) (hX : X = Y) :
    (B.cast ha hX).Trace s k x y p := by subst b; exact ⟨h.models,h.forward⟩

theorem mpr (h : B.Trace s k x y p) (h₁ : Scaled ι α a Y = Scaled ι α a X) (h₂ : Y = X) :
    (Eq.mpr h₁ B).Trace s k x y p := by subst Y; exact h

theorem relax (h : B.Trace s k x y p) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    (B.relax ha hab hb).Trace s k x y p := by
  constructor
  · rw [score_relax]
    exact h.models
  · rw [score_relax]
    exact h.forward

theorem factor (h : B.Trace s k x y p) (t : ℝ) :
    (B.factor t).Trace s k x y (p.times t) := by
  constructor
  · rw [score_factor]
    exact h.models.times t
  · rw [score_factor]
    exact fun he => h.forward (right_ne_zero_of_mul he)

theorem attenuate (h : B.Trace s k x y p) (z : ℂ) (hz : ‖z‖ ≤ 1) (u : Polar) (hu : u.value = z) :
    (B.attenuate z hz).Trace s k x y (u.combine p) := by
  subst z
  constructor
  · rw [score_attenuate]
    exact h.models.multiply u
  · rw [score_attenuate]
    exact fun he => h.forward (right_ne_zero_of_mul he)

theorem filter (h : B.Trace s k x y p) (f : ι → ι → ℂ) (hf : ∀ i j, ‖f i j‖ ≤ 1)
    (u : Polar) (hu : u.value = f y.1 x.1) :
    (B.filter f hf).Trace s k x y (u.combine p) := by
  constructor
  · rw [score_filter]
    have he : f (B.path.forward x).1 x.1 * B.score x = u.value * B.score x := by
      by_cases hz : B.score x = 0
      · rw [hz,mul_zero,mul_zero]
      · rw [h.forward hz,hu]
    rw [he]
    exact h.models.multiply u
  · rw [score_filter]
    exact fun he => h.forward (right_ne_zero_of_mul he)

theorem rename (h : B.Trace s k x y p) (e : α ≃ β) :
    (B.rename e).Trace s k (x.1,e x.2) (y.1,e y.2) p := by
  constructor
  · rw [score_rename,e.symm_apply_apply]
    exact h.models
  · rw [score_rename,e.symm_apply_apply]
    intro hx
    simp only [Scaled.rename,Channel.rename,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
      e.symm_apply_apply,Prod.mk.eta,h.forward hx]
    cases y
    rfl

theorem unused [Nonempty β] (h : B.Trace s k x y p) (v : β) :
    (B.unused β).Trace s k (x.1,v,x.2) (y.1,v,y.2) p := by
  refine ⟨h.models,?_⟩
  intro hx
  change ((B.path.forward x).1,v,(B.path.forward x).2) = _
  rw [h.forward hx]

end Trace
end Scaled
end CoulombDynamics.Leaf
