module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Uniform.Coefficients.Signals

/-!
# The rational script emits the physical preparation instructions
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Coefficients

open CoulombDynamics.Partition Formula

open Execution Function.Embedding

noncomputable section

variable {K n : ℕ}

def asCoin (p : Formula) : Probability where
  val := min 1 (max 0 p.eval.value)
  property := ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem asCoin_eq {p : Formula} {a : Probability} (h : p.eval.value = a.val) : asCoin p = a := by
  have hv : (asCoin p).val = a.val := by
    rw [asCoin]
    simp only [h,max_eq_right a.property.1,min_eq_right a.property.2]
  have he : ∀ a b : Probability, a.val = b.val → a = b := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ hxy
    change x = y at hxy
    subst y
    rfl
  exact he _ _ hv

def stairs (d : Fin n → Formula) : (m : ℕ) → m ≤ n → Code (Fin n)
  | 0, _ => []
  | m+1, h =>
    let i : Fin n := ⟨m,h⟩
    stairs d m (by omega) ++ [Wall.step i (asCoin (d i))]

theorem stairs_eq (d : Fin n → Formula) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (he : ∀ i : Fin n, (d i).eval.value = (Wall.coin f hf i).val) (m : ℕ) (hm : m ≤ n) :
    stairs d m hm = Wall.upto f hf n m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [stairs,Wall.upto,ih,asCoin_eq (he ⟨m,hm⟩)]

namespace Settings

def emit (u : Settings) (D S : Type) [Fintype S] [Address S] (K : ℕ) (upper : Bool) :
    Code (SignalPlan.Wires D S K) :=
  let p : Code (Register.Wires D S K) :=
    Code.onWires inl (Code.onWires inr (Leaf.hadamardAll S)) ++
    Code.onWires inr (stairs (u.level K) (K+1) le_rfl)
  Tag.add p (asCoin u.active) upper

theorem emit_eq {u : Settings} {L : SignalPlan K} (h : u.agrees L)
    (D S : Type) [Fintype S] [Address S] (upper : Bool) : u.emit D S K upper = L.prepare D S upper := by
  let f := Wall.distribution (selectLaw L.coeff L.scale)
  have hf := Wall.distribution_nonneg (selectLaw_nonneg L.coeff L.scale L.nonneg L.fits)
  have he := stairs_eq (u.level K) f hf (level_eq u h) (K+1) le_rfl
  unfold emit
  rw [he,asCoin_eq h.2.2]
  rfl

end Settings
end

end CoulombDynamics.Uniform.Coefficients
