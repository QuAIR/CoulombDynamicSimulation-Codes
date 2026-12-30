module

public import CoulombDynamics.Partition.Buckets

/-!
# Inheritance by the finite, sorted child request

The child is indexed by physical row order, not by an arbitrary
enumeration of its color fiber. Reindexing preserves every support
bound and the full generator.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open ColorWord Finset Model
open scoped Matrix.Norms.L2Operator Classical

variable {W V U ι σ : Type} {n m g N w b Q P S : ℕ} {ξ T : ℝ}

def edgeOrder (e : U ≃ V) : Edge U ≃ Edge V :=
  e.finsetCongr.subtypeEquiv (fun s => by simp [Equiv.finsetCongr_apply])

def pull (e : U ≃ V) (F : Table V ι) : Table U ι :=
  fun s => F (mapEdge e.toEmbedding s)

theorem pull_eq (e : U ≃ V) (F : Table V ι) (s : Edge U) : pull e F s = F (edgeOrder e s) := rfl

theorem pull_bounded [Fintype ι] [DecidableEq ι] (e : U ≃ V) {F : Table V ι}
    (h : Bounded S P ξ T F) : Bounded S P ξ T (pull e F) := by
  refine ⟨fun s => h.continuous (mapEdge e.toEmbedding s), ?_, ?_⟩
  · intro s t ht
    have hc : (mapEdge e.toEmbedding s).val.card = s.val.card := card_map _
    simpa only [pull,envelope,hc] using h.norm (mapEdge e.toEmbedding s) t ht
  · intro s t ht hn
    have hc : (mapEdge e.toEmbedding s).val.card = s.val.card := card_map _
    rw [← hc]
    exact h.size _ _ ht hn

theorem pull_full [Fintype U] [Fintype V] (e : U ≃ V) (F : Table V ι) (t : ℝ) :
    full (pull e F) t = full F t :=
  Fintype.sum_equiv (edgeOrder e) _ _ fun _ => rfl

theorem roster_bucket [NeZero b] (p : Span V) (c : Fin p.count → ZMod b) (j : ZMod b)
    (G : Table V ι) :
    roster (p.bucket c j).e (p.bucket c j).den G =
      pull (Bucket.equiv c j) (child (roster p.e p.den G) c j) := by
  let f := (Bucket.order c j).toEmbedding
  have he : roster f b (roster p.e p.den G) =
      roster (p.bucket c j).e (p.bucket c j).den G := roster_trans _ _ _ _ _
  rw [← he]
  funext s t
  rw [roster, pull, child]
  have hc : (mapEdge (Bucket.equiv c j).toEmbedding s).val.card = s.val.card := card_map _
  have hi : liftEdge c j (mapEdge (Bucket.equiv c j).toEmbedding s) = mapEdge f s := by
    apply Subtype.ext
    simp only [mapEdge,liftEdge,Finset.map_map]
    rfl
  rw [hc,hi]

namespace System

variable {D : System n m g N w σ V} {p : Span V}

theorem roster_separated (D : System n m g N w σ V) (p : Span V) :
    Separated (roster p.e p.den D.G) :=
  fun s t hd a b => (D.roster_supported p s a).commute (D.roster_supported p t b)
    ((disjoint_map _).mpr hd)

theorem Valid.ambient (h : D.Valid p Q P ξ T) (hQ : 4 ≤ Q) (hi : p.internal N Q) :
    Admissible Q P (p.nominal N) ξ T (roster p.e p.den D.G) := by
  refine ⟨D.roster_smooth p, D.roster_separated p, ?_, (h.group hQ hi).scale, ?_⟩
  · rw [← D.nominal_eq p, ← (D.group p).width_eq]
    exact h.bounded
  · rw [Fintype.card_fin]
    exact h.load

theorem Valid.bucket [NeZero b] (h : D.Valid p Q P ξ T) (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ)
    (hi : p.internal N Q) (c : Fin p.count → ZMod b) (hb : b ≤ maxColors Q)
    (hc : ¬Load.rejected Q (p.nominal N / b) c) (j : ZMod b) :
    D.Valid (p.bucket c j) Q P ξ T := by
  have hs := ((D.group p).internal_iff Q).mp hi
  have ha := (h.ambient hQ hi).descend hξ (by omega) hs c (NeZero.pos _) hb hc j
  have hr := ha.scale
  rw [← p.bucket_nominal c j N] at hr
  have hd : (p.bucket c j).den ≤ N := by
    have hp := (p.bucket c j).positive
    have hq : 1 ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
    have h1 : 1 ≤ (p.bucket c j).nominal N := (by linarith : (1:ℝ) ≤ 64*Q).trans hr
    rw [Span.nominal, le_div_iff₀ (by positivity), one_mul] at h1
    exact_mod_cast h1
  have hw : (p.bucket c j).slots N = ⌊2 * (p.nominal N / b)⌋₊ := by
    rw [← p.bucket_nominal c j N, ← D.nominal_eq (p.bucket c j), ← (D.group _).width_eq]
    rfl
  refine ⟨hd,?_,?_,?_⟩
  · rw [hw]
    exact Load.accepted_fits ha.scale hc j
  · rw [p.bucket_nominal]
    exact le_of_not_gt fun hgt => hc ⟨j,hgt⟩
  · rw [roster_bucket, hw]
    exact pull_bounded _ ha.bounded

end System

end CoulombDynamics.Partition.Window
