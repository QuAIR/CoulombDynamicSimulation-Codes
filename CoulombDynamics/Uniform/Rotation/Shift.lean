module

public import CoulombDynamics.Uniform.Rotation.Phase
public import CoulombDynamics.Uniform.Formula.Pi

/-!
# Integer shift and division implement the requested angular samples
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open Formula CoulombDynamics.Frame

def shifted (k : ℕ) (x : Formula) :=
  x.add ((natural 1).div (natural (2^(k+1))))

theorem shifted_cost (k : ℕ) (x : Formula) :
    (shifted k x).cost ≤ x.cost+k+6 := by
  rw [shifted,cost,cost_div,show (natural 1).cost = 1 by decide]
  have h := cost_natural (n:=2^(k+1)) le_rfl
  omega

theorem integer_nearest (k : ℕ) (x : Formula) (u : ℚ) (hu : x.eval.value = u) :
    toFixed (shifted k x) k = nearest k u := by
  rw [toFixed_eq,shifted,eval_add,eval_div,eval_natural,eval_natural,hu,floorCode]
  have hh : (↑u + ((1:ℕ):ℝ) / (↑(2^(k+1):ℕ):ℝ))*2^k =
      ((u*2^k+1/2:ℚ):ℝ) := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [hh,nearest]
  generalize u*2^k+1/2 = a
  exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast Int.floor_le a,
    by exact_mod_cast Int.lt_floor_add_one a⟩

def turns (b : ℕ) (x : Formula) (πscale : Bool) : Formula :=
  if πscale then x.div (natural 2)
  else (x.div (Formula.pi (b+4+x.cost))).div (natural 2)

theorem turns_value (b : ℕ) (x : Formula) :
    (turns b x false).eval.value = (turnRat b x:ℝ) := by
  simp [turns,eval_pi,turnRat,rat_value,div_eq_mul_inv]

theorem turns_scaled (b : ℕ) (x : Formula) :
    (turns b x true).eval.value = ((rat x/2:ℚ):ℝ) := by
  simp [turns,rat_value]

def angleScript (b : ℕ) (x : Formula) (πscale : Bool) := shifted (b+4) (turns b x πscale)

theorem angle_cost (b : ℕ) (x : Formula) (πscale : Bool) :
    (angleScript b x πscale).cost ≤ x.cost + width (b+4+x.cost) + b+16 := by
  apply (shifted_cost _ _).trans
  have h := pi_cost (b+4+x.cost)
  cases πscale <;> simp only [turns,Bool.false_eq_true,ite_false,ite_true,cost_div,
    show (natural 2).cost = 2 by decide] <;> omega

theorem angle_radian (b : ℕ) (x : Formula) :
    toFixed (angleScript b x false) (b+4) = (radian b x).code :=
  integer_nearest _ _ _ (turns_value _ _)

theorem angle_multiple (b : ℕ) (x : Formula) :
    toFixed (angleScript b x true) (b+4) = (multiple b x).code :=
  integer_nearest _ _ _ (turns_scaled _ _)

end CoulombDynamics.Uniform.Rotation
