module

public import CoulombDynamics.Partition.Offspring
public import CoulombDynamics.Partition.LocalSlice

/-!
# Physical subgroups of a colored trajectory

The generators of a child are matrices only on the dynamical sites with
that color. Their sizes are independent of the number of spectators.
Every time-ordered child is tensored with the identity when compared to
the ambient evolution.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Matrix Subsystem
open CoulombDynamics.Frame (Supported)
open scoped Matrix.Norms.L2Operator Classical

variable {I V β : Type*} {b slots Q P : ℕ} {T R ξ : ℝ}
  {label : I → V} {G : Table V (I → β)}

def Recorded (label : I → V) (G : Table V (I → β)) : Prop :=
  ∀ e t, Supported label e.val (G e t)

abbrev active (label : I → V) (c : V → ZMod b) (j : ZMod b) (i : I) := c (label i) = j

abbrev Active (label : I → V) (c : V → ZMod b) (j : ZMod b) := Subtype (active label c j)

def subLabel (label : I → V) (c : V → ZMod b) (j : ZMod b) :
    Active label c j → Fiber c j := fun i => ⟨label i.val, i.property⟩

def localChild (label : I → V) (G : Table V (I → β)) (c : V → ZMod b) (j : ZMod b) (a : β) :
    Table (Fiber c j) (Active label c j → β) :=
  fun e t => slice (separate (active label c j) β) (fun _ => a) (child G c j e t)

theorem Recorded.lifted (h : Recorded label G) (c : V → ZMod b) (j : ZMod b)
    (e : Edge (Fiber c j)) (t : ℝ) :
    Supported label (liftEdge c j e).val (child G c j e t) := by
  rw [child, ← Complex.coe_smul]
  exact (h _ _).smul _

theorem Recorded.localChild (h : Recorded label G) (c : V → ZMod b) (j : ZMod b) (a : β) :
    Recorded (subLabel label c j) (ColorWord.localChild label G c j a) := by
  intro e t
  apply slice_supported _ _ _ _ (h.lifted c j e t)
  intro i hi
  obtain ⟨x, hx, hxi⟩ := Finset.mem_map.mp hi
  have he : x = subLabel label c j i := Subtype.ext hxi
  exact he ▸ hx

theorem Smooth.localChild (h : Smooth G) [Fintype I] [DecidableEq I] [Fintype β]
    (label : I → V) (c : V → ZMod b) (j : ZMod b) (a : β) :
    Smooth (ColorWord.localChild label G c j a) :=
  ⟨fun e => slice_continuous _ _ ((h.child c j).continuous e),
    fun e t => slice_skew _ _ ((h.child c j).skew e t)⟩

variable [Fintype I] [DecidableEq I] [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
theorem Recorded.separated [DecidableEq V] (h : Recorded label G) : Separated G :=
  fun e f hd s t => (h e s).commute (h f t) hd

theorem localChild_bound (hg : Smooth G) (label : I → V) (c : V → ZMod b) (j : ZMod b) (a : β)
    (h : Bounded slots P ξ T (child G c j)) :
    Bounded slots P ξ T (localChild label G c j a) := by
  refine ⟨fun e => ((hg.localChild label c j a).continuous e).continuousOn, ?_, ?_⟩
  · intro e t ht
    exact (slice_norm _ _ _).trans (h.norm e t ht)
  · intro e t ht hn
    exact h.size e t ht (fun h0 => hn (by simp [localChild, h0, slice]))

theorem Recorded.restore [Fintype V] (h : Recorded label G) (c : V → ZMod b) (j : ZMod b)
    (a : β) (t : ℝ) :
    inflate (separate (active label c j) β) (full (ColorWord.localChild label G c j a) t) =
      full (child G c j) t := by
  rw [full, full, inflate_sum]
  exact Finset.sum_congr rfl fun e _ => inflate_slice _ _ (h.lifted c j e t)
    (fun i hi => liftEdge_color c j e (label i) hi)

theorem Recorded.restore_path [Fintype V] (h : Recorded label G) (hg : Smooth G)
    (c : V → ZMod b) (j : ZMod b) (a : β) (t : ℝ) :
    inflate (separate (active label c j) β) (path (ColorWord.localChild label G c j a) t) =
      path (child G c j) t := by
  have hc := hg.localChild label c j a
  rw [path, ← inflate_ordered _ hc.full_continuous hc.full_skew, path]
  simp only [h.restore]

variable [Fintype V] [DecidableEq V]

theorem Recorded.factor [NeZero b] (h : Recorded label G) (hg : Smooth G)
    (c : V → ZMod b) (a : β) (t : ℝ) :
    colorPath G c t = (Finset.univ.toList.map fun j =>
      inflate (separate (active label c j) β) (path (ColorWord.localChild label G c j a) t)).prod := by
  rw [colorPath_factor hg h.separated]
  simp only [h.restore_path hg]

theorem Admissible.descend_local (h : Admissible Q P R ξ T G) (hr : Recorded label G)
    (hξ : 0 ≤ ξ) (hQ : 0 < Q) (hs : 64 * Q * maxColors Q ≤ R)
    (c : V → ZMod b) (hb : 0 < b) (hb' : b ≤ maxColors Q)
    (hc : ¬Load.rejected Q (R / b) c) (j : ZMod b) (a : β) :
    Admissible Q P (R / b) ξ T (localChild label G c j a) := by
  have h' := h.descend hξ hQ hs c hb hb' hc j
  exact ⟨h.smooth.localChild label c j a, (hr.localChild c j a).separated,
    localChild_bound h.smooth label c j a h'.bounded, h'.scale, h'.load⟩

end CoulombDynamics.Partition.ColorWord
