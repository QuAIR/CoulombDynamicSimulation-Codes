import Results

open CoulombDynamics CoulombDynamics.Model CoulombDynamics.Frame Matrix
open scoped ComplexConjugate

namespace CoulombDynamics.Tests.Boundary
noncomputable section

def zeroConfig : Config 1 1 1 := fun _ => (fun _ => 1, 0)
def rightConfig : Config 1 1 1 := fun _ => (fun j => if j = 0 then 2 else 1, 0)
def step : Model.Lattice := ![1, 0, 0]

example (x : Config 1 1 1) : shift (kick 0 step) x rightConfig = 0 := by
  apply shift_kills_exit _ _ 0 0
  right
  decide

example (p : Parameters) : (pairTerm p 0 0 0 : Op 1 1 1) = 0 := pairTerm_zero _ _ _
example (p : Parameters) : (nuclearTerm p 0 0 : Op 1 1 1) = 0 := nuclearTerm_zero _ _

example (p : Parameters) (y : Fin 3 → ℝ) :
    sourceAmp p 1 y (-step) = conj (sourceAmp p 1 y step) := sourceAmp_neg _ _ _ _

example (X : Op 1 1 1) :
    low (energy 4) 2 X rightConfig zeroConfig = X rightConfig zeroConfig ∧
    invGap (energy 4) 2 X rightConfig zeroConfig = 0 := by
  apply closed_boundary
  norm_num [energy, zeroConfig, rightConfig, Model.sq, idx, Fin.sum_univ_succ]

example : firstAxis (![3, -3, 1] : Model.Lattice) = 0 := by
  have h := firstAxis_le (![3, -3, 1] : Model.Lattice) 0 (by decide)
  omega

end
end CoulombDynamics.Tests.Boundary
