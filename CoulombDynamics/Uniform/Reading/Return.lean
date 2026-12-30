module

public import CoulombDynamics.Uniform.Reading.Horizon
public import CoulombDynamics.Returns.Replacement

/-!
# Transport every prescribed output without resetting the workspace
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Reading

open Execution Model CoulombDynamics.Frame Returns

open scoped Matrix.Norms.L2Operator

variable {n m g C w L : ℕ} {p : Parameters} {ε : ℝ} {x : Reading}
    {gaps : List ℝ} {l : Run n m g w} {mode : Picture}

theorem duration {α : Type} {d : List ℝ} {l u v : Timeline α}
    (hd : l.gaps = d) (hp : ∀ t ∈ d, 0 < t) (he : l = u ++ v) :
    0 ≤ 0+u.elapsed ∧ 0+u.elapsed ≤ d.sum := by
  rw [he,Timeline.gaps_append] at hd
  subst d
  have hu : 0 ≤ u.gaps.sum := List.sum_nonneg fun z hz =>
    (hp z (List.mem_append_left _ hz)).le
  have hv : 0 ≤ v.gaps.sum := List.sum_nonneg fun z hz =>
    (hp z (List.mem_append_right _ hz)).le
  rw [zero_add,List.sum_append,Timeline.elapsed]
  exact ⟨hu,le_add_of_nonneg_right hv⟩

theorem Matches.run (h : x.Matches n m C L p gaps.sum ε)
    (hp : ∀ t ∈ gaps, 0 < t) (hk : 1 ≤ gaps.length) (a : ℕ)
    (done : let q := x.model (digits C L)
            RunSpec q mode (tolerance L) gaps (returnBound a n m gaps.length q gaps.sum) l) :
    RunSpec p mode ε gaps (returnBound (2*a) n m gaps.length p gaps.sum) l := by
  have hc : CleanReturns (recordCode m g) mode p ε l := by
    intro u v he
    obtain ⟨ht,hu⟩ := duration done.1 hp he
    have htgt := h.cut (g:=g) mode ht hu
    rw [norm_sub_rev] at htgt
    exact ((done.2.2.1 u v he).replace htgt).weaken
      (by linarith [h.room,tolerance_pos L])
  exact ⟨done.1,done.2.1.trans (h.returnCost a hk),hc,hc.reduced,hc.certified⟩

end CoulombDynamics.Uniform.Reading
