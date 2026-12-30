module

public import CoulombDynamics.Uniform.Coefficients.Ratio

/-!
# Integer labels for the inner and outer signal rotations
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Coefficients

open CoulombDynamics.Partition Formula

open ColorWord

variable {Q K B A : ℕ}

structure Settings where
  base : ℕ
  spacing : ℕ
  scale : Formula
  active : Formula

def inner (Q : ℕ) : Settings :=
  let s := (natural Q).div (natural (Q+1))
  ⟨32*Q,64*Q,s,((natural 2).mul s).inv⟩

def outer (B : ℕ) : Settings :=
  ⟨B,64,(natural 1).div (natural 2),natural 1⟩

namespace Settings

variable (u : Settings)

def agrees (L : SignalPlan K) : Prop :=
  (∀ i, L.coeff i = weight u.base u.spacing K i.val) ∧ u.scale.eval.value = L.scale ∧
    u.active.eval.value = L.active.val

def level (K : ℕ) (i : Fin (K+1)) :=
  selector u.base u.spacing K u.scale i

noncomputable def coin (L : SignalPlan K) (i : Fin (K+1)) :=
  Wall.coin (Wall.distribution (selectLaw L.coeff L.scale))
    (Wall.distribution_nonneg (selectLaw_nonneg L.coeff L.scale L.nonneg L.fits)) i

theorem level_eq {L : SignalPlan K} (h : u.agrees L) (i : Fin (K+1)) :
    (u.level K i).eval.value = (coin L i).val :=
  selector_correct _ _ h.1 h.2.1 i

theorem inner_agrees (hQ : 4 ≤ Q) : (inner Q).agrees (SignalPlan.inner hQ) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · simp [inner,SignalPlan.inner,amplitude]
  · simp [inner,SignalPlan.inner,Probability.forward,forwardShare,amplitude]

theorem outer_agrees (hB : 2 ≤ B) (hK : 0 < K) :
    (outer B).agrees (SignalPlan.outer hB hK) := by
  refine ⟨fun _ => rfl,?_,?_⟩ <;> simp [outer,SignalPlan.outer]

def cost (K : ℕ) := selectorCost u.base u.spacing K u.scale.cost + u.active.cost

theorem cost_active (K : ℕ) : u.active.cost ≤ u.cost K := Nat.le_add_left _ _

theorem cost_level (K : ℕ) (i : Fin (K+1)) : (u.level K i).cost ≤ u.cost K :=
  (selector_cost _ _ _ _ _).trans (Nat.le_add_right _ _)

end Settings

end CoulombDynamics.Uniform.Coefficients
