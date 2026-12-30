import Results

/-! Exact finite regression tests. No external simulation is used. -/

noncomputable section
namespace CoulombDynamics.Tests

open Execution Model Matrix
open Workspace.Borrow
open scoped Matrix.Norms.L2Operator

/-- A genuine two-electron Slater vector using opposite spin labels. -/
theorem two_spins :
    ∃ ψ : Config 2 1 2 → ℂ, Fermion.Alternating ψ ∧ Fermion.pair ψ ψ = 1 :=
  Fermion.two_electron (ι:=Record 1 2) (fun _ => 1,0) (fun _ => 1,1)
    (by intro h; exact zero_ne_one (congrArg Prod.snd h))

/-- Both promised disjoint pairs lend one qubit and share the same scratch bank. -/
theorem two_donors (ψ : Config 4 1 2 → ℂ) (h : Fermion.Alternating ψ) :
    let e := pairs 0 (show 0+2*2 ≤ 4 by decide)
    let s := Function.Embedding.refl (Fin (width 1 2+1))
    let B := recordsBank e (order 1 2) s
    let t := (⟨0,width_pos 2 le_rfl⟩ : Fin (width 1 2))
    let φ := Code.eval (B.collect t) *ᵥ (encode (legal 4 1 2 (Fin (width 1 2+1))) *ᵥ ψ)
    ZeroOn (B.outputs t) φ ∧ ZeroOn B.scratch φ :=
  collect_legal _ _ le_rfl h

example : (∑ i : Fin 4, ∑ j, Partition.pairWeight i j ^ 2) / (4:ℝ)^2 = 3 := by
  convert Partition.repeated_pair (b:=4) (by decide) using 1; norm_num

example : (∑ i : Fin 4, ∑ j, ∑ k, Partition.pairWeight i j * Partition.pairWeight j k)
    / (4:ℝ)^3 = 0 := by
  simpa using Partition.adjacent_pairs 4

example : Returns.effective 4 [1,2,7,8] = 11/4 := by
  norm_num [Returns.effective,min_def]

example : FinalTime.subdivisions 3 (7/(4:ℝ)) = 7 := by
  norm_num [FinalTime.subdivisions]

example : (Leaf.Grid.sortTimes [2,7,2,4])[2]? = some 2 := by
  rw [← Workspace.Sampling.rank_sort]
  decide

example : (Leaf.Grid.sortTimes [2,7,2,4])[3]? = some 2 := by
  rw [← Workspace.Sampling.rank_sort]
  decide

example : Leaf.Grid.cut (2^6) (Leaf.Grid.tilt (1/2) 1 4) = 2 := by
  rw [Workspace.Sampling.cut_tilt _ _ (by norm_num)]
  decide

end CoulombDynamics.Tests
