module

public import CoulombDynamics.Partition.Interaction

/-!
# Time ordering for disjoint generators

A fixed matrix commuting with the generator at every time commutes with
the whole propagator. Applying this fact at each time in a second family
gives an exact serial product in any chosen order.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Matrix
open scoped Matrix.Norms.L2Operator BigOperators

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] {F G U : ℝ → Matrix ι ι ℂ}

theorem ordered_initial (hF : Continuous F) (hsk : ∀ t, (F t)ᴴ = -F t)
    (hU : ∀ s, HasDerivAt U (F s * U s) s) (t : ℝ) :
    U t = Frame.ordered F t * U 0 := by
  let f := fun s => (Frame.ordered F s)ᴴ * U s
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    apply ((Frame.adjoint_ordered_deriv hF hsk s).mul (hU s)).congr_deriv
    simp only [neg_mul, mul_assoc, neg_add_cancel]
  have he := is_const_of_deriv_eq_zero (f := f)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have hu : Frame.ordered F t * (Frame.ordered F t)ᴴ = 1 := (Frame.ordered_unitary hF hsk t).2
  have he' := congrArg (Frame.ordered F t * ·) he
  simpa [f, ← Matrix.mul_assoc, hu] using he'

theorem ordered_commute (hF : Continuous F) (hsk : ∀ t, (F t)ᴴ = -F t)
    (X : Matrix ι ι ℂ) (hX : ∀ t, Commute X (F t)) (t : ℝ) :
    Commute X (Frame.ordered F t) := by
  have hU (s : ℝ) : HasDerivAt (fun u => X * Frame.ordered F u)
      (F s * (X * Frame.ordered F s)) s := by
    apply ((Frame.ordered_deriv hF s).const_mul X).congr_deriv
    simp only [← Matrix.mul_assoc, (hX s).eq]
  simpa [Commute, SemiconjBy] using ordered_initial hF hsk hU t

theorem ordered_add (hF : Continuous F) (hskF : ∀ t, (F t)ᴴ = -F t)
    (hG : Continuous G) (hskG : ∀ t, (G t)ᴴ = -G t)
    (hFG : ∀ s t, Commute (F s) (G t)) (t : ℝ) :
    Frame.ordered (fun s => F s + G s) t = Frame.ordered F t * Frame.ordered G t := by
  have hsk (s : ℝ) : (F s + G s)ᴴ = -(F s + G s) := by
    simp [hskF, hskG, add_comm]
  have hU (s : ℝ) : HasDerivAt (fun u => Frame.ordered F u * Frame.ordered G u)
      ((F s + G s) * (Frame.ordered F s * Frame.ordered G s)) s := by
    have h := ordered_commute hF hskF (G s) (fun u => (hFG u s).symm) s
    apply ((Frame.ordered_deriv hF s).mul (Frame.ordered_deriv hG s)).congr_deriv
    simp only [add_mul, ← Matrix.mul_assoc, h.eq]
  simpa using (ordered_initial (F := fun s => F s + G s) (hF.add hG) hsk hU t).symm

theorem ordered_sum_list [DecidableEq J] (A : J → ℝ → Matrix ι ι ℂ)
    (hA : ∀ j, Continuous (A j)) (hsk : ∀ j t, (A j t)ᴴ = -A j t)
    (hcomm : ∀ i j, i ≠ j → ∀ s t, Commute (A i s) (A j t))
    (l : List J) (hl : l.Nodup) (t : ℝ) :
    Frame.ordered (fun u => ∑ j ∈ l.toFinset, A j u) t =
      (l.map (fun j => Frame.ordered (A j) t)).prod := by
  induction l with
  | nil =>
    have hU (s : ℝ) : HasDerivAt (fun _ : ℝ => (1 : Matrix ι ι ℂ))
        ((0 : Matrix ι ι ℂ) * 1) s := by simpa using hasDerivAt_const s (1 : Matrix ι ι ℂ)
    simpa using (ordered_initial (F := fun _ => 0) continuous_const
      (fun _ => by simp) hU t).symm
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hi' : i ∉ l.toFinset := by simpa using hi
    simp only [List.toFinset_cons, sum_insert hi', List.map_cons, List.prod_cons]
    rw [← ih hl]
    refine ordered_add (hA i) (hsk i) (continuous_finsetSum _ fun j _ => hA j) ?_ ?_ t
    · intro u
      simp [Matrix.conjTranspose_sum, hsk, Finset.sum_neg_distrib]
    · intro s u
      exact Commute.sum_right _ _ _ (fun j hj => hcomm i j (fun h => hi' (h ▸ hj)) s u)

theorem ordered_families [Fintype J] (A : J → ℝ → Matrix ι ι ℂ)
    (hA : ∀ j, Continuous (A j)) (hsk : ∀ j t, (A j t)ᴴ = -A j t)
    (hcomm : ∀ i j, i ≠ j → ∀ s t, Commute (A i s) (A j t))
    (t : ℝ) :
    Frame.ordered (fun u => ∑ j, A j u) t =
      (univ.toList.map (fun j => Frame.ordered (A j) t)).prod := by
  classical
  simpa using ordered_sum_list A hA hsk hcomm univ.toList (nodup_toList _) t

end CoulombDynamics.Partition.ColorWord
