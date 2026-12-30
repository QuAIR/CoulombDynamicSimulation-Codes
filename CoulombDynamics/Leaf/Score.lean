module

public import CoulombDynamics.Leaf.Attenuation
public import CoulombDynamics.Leaf.Prediction

/-!
# Scaled amplitudes along an addressed path

The score is the signed amplitude times the declared normalization.
Changing the normalization leaves the score invariant. This cancellation
lets the integer evaluator carry only the factors that survive in the
physical path.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

namespace Scaled

variable {ι α β : Type*} [DecidableEq ι] [Fintype α] [Fintype β]
  {X Y : Matrix ι ι ℂ} {a b : ℝ}

def score (B : Scaled ι α a X) (x : ι × α) : ℂ := (a:ℂ) * B.path.amp x

@[simp] theorem score_zero (a : ℝ) (x : ι × α) : (zero ι α a).score x = 0 := mul_zero _

@[simp] theorem score_cast (B : Scaled ι α a X) (ha : a = b) (hX : X = Y) (x : ι × α) :
    (B.cast ha hX).score x = B.score x := by subst b; rfl

@[simp] theorem score_rename (B : Scaled ι α a X) (e : α ≃ β) (i : ι) (x : β) :
    (B.rename e).score (i,x) = B.score (i,e.symm x) := rfl

@[simp] theorem score_unused (B : Scaled ι α a X) [Nonempty β] (i : ι) (j : β) (x : α) :
    (B.unused β).score (i,j,x) = B.score (i,x) := rfl

@[simp] theorem score_relax (B : Scaled ι α a X) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : 0 < b) (x : ι × α) :
    (B.relax ha hab hb).score x = B.score x := by
  change (b:ℂ) * (((a/b:ℝ):ℂ) * _) = (a:ℂ) * _
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hb.ne']

@[simp] theorem score_attenuate (B : Scaled ι α a X) (z : ℂ) (hz : ‖z‖ ≤ 1) (x : ι × α) :
    (B.attenuate z hz).score x = z * B.score x := mul_left_comm _ _ _

@[simp] theorem score_neg (B : Scaled ι α a X) (x : ι × α) :
    B.neg.score x = - B.score x := by rw [neg,score_cast,score_attenuate,neg_one_mul]

@[simp] theorem score_factor (B : Scaled ι α a X) (t : ℝ) (x : ι × α) :
    (B.factor t).score x = (t:ℂ) * B.score x := by
  change ((t*a:ℝ):ℂ) * _ = _
  rw [Complex.ofReal_mul,mul_assoc]
  rfl

@[simp] theorem score_filter (B : Scaled ι α a X) (f : ι → ι → ℂ)
    (hf : ∀ i j, ‖f i j‖ ≤ 1) (x : ι × α) :
    (B.filter f hf).score x = f (B.path.forward x).1 x.1 * B.score x := mul_left_comm _ _ _

@[simp] theorem score_pass (B : Scaled ι α a X) (E : ι → ℝ) (r : ℝ) (x : ι × α) :
    (B.pass E r).score x =
      if |E (B.path.forward x).1 - E x.1| ≤ r then B.score x else 0 := by
  rw [pass,score_cast,score_filter,ite_mul,one_mul,zero_mul]

@[simp] theorem score_mul [Fintype ι] (B : Scaled ι α a X) (C : Scaled ι β b Y)
    (i : ι) (u : β) (v : α) :
    (B.mul C).score (i,u,v) = B.score ((C.path.forward (i,u)).1,v) * C.score (i,u) := by
  rw [score,Complex.ofReal_mul,score,score]
  change _ * (B.path.amp _ * C.path.amp _) = _
  ring

theorem score_add (B : Scaled ι α a X) (C : Scaled ι α a Y)
    (i : ι) (d : Fin 2) (u : α) :
    (B.add C).score (i,d,u) = 2 * (if d=0 then B.score (i,u) else C.score (i,u)) := by
  rw [add,score,Complex.ofReal_mul,Complex.ofReal_ofNat]
  change 2 * (a:ℂ) * (if d=0 then B.path else C.path).amp (i,u) = _
  split <;> rw [mul_assoc] <;> rfl

theorem score_bracket [Fintype ι] (B : Scaled ι α a X) (C : Scaled ι β b Y)
    (i : ι) (d : Fin 2) (u : α) (v : β) :
    (B.bracket C).score (i,d,u,v) =
      if d=0 then 2 * (B.score ((C.path.forward (i,v)).1,u) * C.score (i,v))
      else -2 * (C.score ((B.path.forward (i,u)).1,v) * B.score (i,u)) := by
  simp only [bracket,score_cast,score_add,score_neg,score_rename,score_mul]
  split
  · exact congrArg ((2:ℂ) * ·) (score_mul B C i v u)
  · ring

theorem score_band {E : ι → ℝ} {r : ℝ} (B : Scaled ι α a (Frame.pass E (2*r) X))
    (hr : 0 < r) (x : ι × α) :
    (B.band hr).score x =
      let z := E (B.path.forward x).1 - E x.1
      if r < |z| ∧ |z| ≤ 2*r then B.score x / (z:ℂ) else 0 := by
  rw [band,score_cast,score_factor,score_filter,signedRatio]
  dsimp only
  split
  · have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [Complex.ofReal_inv, ← mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ hn]
    ring
  · simp

end Scaled
end CoulombDynamics.Leaf
