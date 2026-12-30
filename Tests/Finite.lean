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

/-- Two passes surround a single cut even if it has an empty core. -/
example (g : Gate Unit) (h : ℝ) :
    let t : Returns.Timeline Unit := [⟨h,[]⟩]
    (Uniform.Preparation.passes [g] t).gaps = [h] ∧
      (Uniform.Preparation.passes [g] t).word = [g,g] := by
  exact ⟨rfl,rfl⟩

/-- The trailer is absent from earlier cuts. -/
example (g k : Gate Unit) (h : ℝ) :
    let t : Returns.Timeline Unit := [⟨h,[k]⟩,⟨h,[]⟩]
    Returns.Timeline.word ((Uniform.Preparation.passes [g] t).take 1) = [g,k] ∧
      (Uniform.Preparation.passes [g] t).word = [g,k,g] := by
  exact ⟨rfl,rfl⟩

/-- A negative signed time reading can round up to zero. The division
in the startup circuit still rounds the positive ratio upward. -/
example : Uniform.Startup.Ratio.eval 1 1 4 5 (-1) 6 = 91 := by
  rw [Uniform.Startup.Ratio.outputs (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  decide

example : Uniform.Startup.Scan.test 4 (-5) = 0 ∧ Uniform.Startup.Scan.test 4 5 = 1 := by
  rw [Uniform.Startup.Scan.correct (by decide),Uniform.Startup.Scan.correct (by decide)]
  decide

open Uniform.Reading

/-- A coordinate just below zero wraps to the last cell. The upper
endpoint wraps to zero. The reader converts from three fractional bits
to five and its result agrees with the mathematical floor. -/
example :
    Reader.read 10 3 5 (-1) .coord = 28 ∧
    Reader.read 10 3 5 8 .coord = 0 ∧
    Model.floorCode 5 (Int.fract (gridValue 3 (-1))) = 28 := by
  refine ⟨?_,?_,?_⟩
  · rw [Reader.executed (by decide) (by decide) (by decide)]
    decide
  · rw [Reader.executed (by decide) (by decide) (by decide)]
    decide
  · rw [fractional,← convert_eq]
    decide

/-- The charge is kept strictly positive even when its answer is zero.
The lower time estimate may be zero while the horizon is still positive. -/
example :
    Reader.read 10 3 5 0 .amount = 4 ∧
    Reader.read 10 3 5 (-1) .time = 0 ∧
    Reader.read 10 3 5 (-1) .horizon = 32 := by
  refine ⟨?_,?_,?_⟩ <;>
    rw [Reader.executed (by decide) (by decide) (by decide)] <;> decide

def emptyBox (u : ℝ) (hu : 1 ≤ u) : Parameters where
  side := u
  sources := 0
  charge _ := 1
  position _ _ := 0
  side_ge := hu
  charge_pos _ := zero_lt_one

/-- The same finite data and circuit serve every sufficiently large
box at once, with no bound on the physical side length. -/
example {T ε : ℝ} (ht : 0 ≤ T) (he : 0 < ε) (he' : ε < 1/2) :
    let L := budgetLog 2 1 T ε
    ∃ x : Uniform.Reading,
      (∀ u (hu : 1 ≤ u), (2:ℝ)^digits 0 L ≤ u →
        x.Matches 2 1 0 L (emptyBox u hu) T ε) ∧
      ∃ (r : Overhead) (j : ℕ), j ≤ 2*L+9 ∧
        FinalTime.SharedWord (FinalTime.Labelled (n:=2) (m:=1) (g:=1)) x 0 L .full r j := by
  intro L
  let b := digits 0 L
  let d := (2:ℝ)^b
  have hd : 1 ≤ d := one_le_pow₀ (by norm_num)
  let x := capture (Uniform.witness (emptyBox d hd) T) b
  have hx (u : ℝ) (hu : 1 ≤ u) (h : d ≤ u) :
      x.Matches 2 1 0 L (emptyBox u hu) T ε := by
    refine ⟨⟨?_,by decide,le_rfl,ht,he,he'⟩,le_rfl,Nat.le_add_right _ _,Uniform.witness _ _,?_⟩
    · refine ⟨Nat.zero_le _,?_⟩
      change (∑ _ : Fin 0, (1:ℝ)) ≤ _
      simp
    · let panel (v : ℝ) : Uniform.Reading :=
        ⟨0,floorCode b v,floorCode b T,fun _ => floorCode b 1,
          fun _ _ => floorCode b (Int.fract 0)⟩
      exact congrArg panel ((min_self d).trans (min_eq_right h).symm)
  obtain ⟨r,_,_,_,h⟩ := FinalTime.shared 1 0 1 le_rfl
  obtain ⟨_,_,_,_,_,hj,hy,_⟩ := h x (n:=2) (m:=1) (L:=L) ⟨_,_,_,hx d hd le_rfl⟩
  exact ⟨x,hx,r,_,hj,hy⟩

end CoulombDynamics.Tests
