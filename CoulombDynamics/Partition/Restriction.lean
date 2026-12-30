module

public import CoulombDynamics.Partition.Factorization
public import CoulombDynamics.Partition.Internal

/-!
# Exact color restrictions

Each child has exactly the records with the chosen color. Its generators
still act on the parent space, allowing spectators and empty children.
The nonempty support condition ensures that a monochromatic term occurs
in exactly one child.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Matrix
open scoped Matrix.Norms.L2Operator Classical BigOperators

variable {V ι : Type*} {b slots n P : ℕ} {ξ T : ℝ} {G : Table V ι}

/-- Locality at different times, in the common ambient representation. -/
def Separated [Fintype ι] (G : Table V ι) : Prop :=
  ∀ e f, Disjoint e.val f.val → ∀ s t, Commute (G e s) (G f t)

def liftEdge (c : V → ZMod b) (j : ZMod b) (e : Edge (Fiber c j)) : Edge V :=
  ⟨e.val.map (Function.Embedding.subtype _), e.property.map⟩

theorem liftEdge_card (c : V → ZMod b) (j : ZMod b) (e : Edge (Fiber c j)) :
    (liftEdge c j e).val.card = e.val.card := Finset.card_map _

theorem liftEdge_color (c : V → ZMod b) (j : ZMod b) (e : Edge (Fiber c j)) :
    ∀ x ∈ (liftEdge c j e).val, c x = j :=
  fun _ hx => e.val.property_of_mem_map_subtype hx

theorem liftEdge_injective (c : V → ZMod b) (j : ZMod b) :
    Function.Injective (liftEdge c j) := by
  intro e f h
  exact Subtype.ext (Finset.map_inj.mp (congrArg Subtype.val h))

theorem exists_liftEdge (c : V → ZMod b) (j : ZMod b) (e : Edge V)
    (he : ∀ x ∈ e.val, c x = j) : ∃ f, liftEdge c j f = e := by
  have hx : (e.val.subtype fun x => c x = j).Nonempty :=
    ⟨⟨_, he _ e.anchor_mem⟩, mem_subtype.mpr e.anchor_mem⟩
  exact ⟨⟨_, hx⟩, Subtype.ext (subtype_map_of_mem he)⟩

/-- Rescaling accumulates exactly one power per vertex after the first. -/
def child (G : Table V ι) (c : V → ZMod b) (j : ZMod b) : Table (Fiber c j) ι :=
  fun e t => (b : ℝ) ^ (e.val.card - 1) • G (liftEdge c j e) t

theorem Separated.child [Fintype ι] (h : Separated G) (c : V → ZMod b) (j : ZMod b) :
    Separated (ColorWord.child G c j) := by
  intro e f hdis s t
  have hf := h (liftEdge c j e) (liftEdge c j f) ((disjoint_map _).mpr hdis) s t
  unfold Commute SemiconjBy
  simp only [ColorWord.child, Matrix.smul_mul, Matrix.mul_smul, hf.eq]
  rw [smul_comm]

theorem Smooth.child (h : Smooth G) (c : V → ZMod b) (j : ZMod b) :
    Smooth (ColorWord.child G c j) := by
  refine ⟨fun e => (h.continuous (liftEdge c j e)).const_smul ((b : ℝ) ^ (e.val.card - 1)), ?_⟩
  intro e t
  simp [ColorWord.child, h.skew]

variable [Fintype V]

theorem fiber_card (c : V → ZMod b) (j : ZMod b) :
    Fintype.card (Fiber c j) = Load.count c j := Fintype.card_subtype _

theorem full_child (G : Table V ι) (c : V → ZMod b) (j : ZMod b) (t : ℝ) :
    full (ColorWord.child G c j) t =
      ∑ e : Edge V, if ∀ x ∈ e.val, c x = j then
        (b : ℝ) ^ (e.val.card - 1) • G e t else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun e _ => liftEdge c j e)
    (fun e _ => mem_filter.mpr ⟨mem_univ _, liftEdge_color c j e⟩)
    (fun _ _ _ _ h => liftEdge_injective c j h) ?_ ?_
  · intro e he
    obtain ⟨f, hf⟩ := exists_liftEdge c j e (mem_filter.mp he).2
    exact ⟨f, mem_univ _, hf⟩
  · intro e _
    simp only [ColorWord.child, liftEdge_card]

theorem colored_eq_sum [NeZero b] (G : Table V ι) (c : V → ZMod b) (t : ℝ) :
    colored G c t = ∑ j, full (ColorWord.child G c j) t := by
  simp only [colored, full_child]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single (c e.anchor)]
  · rw [Edge.scaled, Edge.mono]
    split
    · rfl
    · rw [zero_smul]
  · intro j _ hj
    exact ite_eq_right fun h => hj (h _ e.anchor_mem).symm
  · simp

theorem Separated.child_commute [Fintype ι] (h : Separated G) (c : V → ZMod b)
    (i j : ZMod b) (hij : i ≠ j) (s t : ℝ) :
    Commute (full (ColorWord.child G c i) s) (full (ColorWord.child G c j) t) := by
  refine Commute.sum_left _ _ _ fun e _ => Commute.sum_right _ _ _ fun f _ => ?_
  have hd : Disjoint (liftEdge c i e).val (liftEdge c j f).val :=
    Finset.disjoint_left.mpr fun x hx hy => hij
      ((liftEdge_color c i e x hx).symm.trans (liftEdge_color c j f x hy))
  unfold Commute SemiconjBy
  simp only [ColorWord.child, Matrix.smul_mul, Matrix.mul_smul, (h _ _ hd s t).eq]
  rw [smul_comm]

variable [Fintype ι] [DecidableEq ι]

theorem colorPath_factor [NeZero b] (hg : Smooth G) (h : Separated G)
    (c : V → ZMod b) (t : ℝ) :
    colorPath G c t =
      (univ.toList.map (fun j => path (ColorWord.child G c j) t)).prod := by
  rw [colorPath, show colored G c = _ from funext (colored_eq_sum G c)]
  exact ordered_families (fun j => full (ColorWord.child G c j))
    (fun j => (hg.child c j).full_continuous) (fun j => (hg.child c j).full_skew)
    (h.child_commute c) t

end CoulombDynamics.Partition.ColorWord
